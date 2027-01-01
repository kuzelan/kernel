(* K1.11. Register effects of execute in the wrapper. At stop, stays_stuck already covers the self-jump. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K12 Require Import Registers.
From K1 Require Import Representable Rights Slots Masked Unlocked Packed Code Routine PmpCalls.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma commit_private : forall p access, p <> Machine ->
  check_CSR (Z_to_bv 12 0x340) p access = returnM false.
Proof. intros p access H. destruct p; try contradiction; reflexivity. Qed.

(* The same write clears the marker on entry and commits t3 on success. *)
Lemma commit_mark mem s r v : register_lookup cur_privilege s = Machine -> 0 <= r < 32 -> held s r = v ->
  exists n, Serves mem s (execute (CSRReg (Z_to_bv 12 0x340, xreg r, xreg 0, CSRRW)))
    (Retire_Success tt) [put_reg mscratch v] [] n.
Proof.
  intros M R X. apply (pmp_write_csr _ _ _ _ v _ R X).
  eexists. do 2 reads_any. eapply serves_write; [reflexivity|]. reads_any. all_done.
Qed.

(* AUIPC reads the address of the second instruction. ADDI reaches stop from there. *)
Lemma commit_pc mem s a : register_lookup PC s = Z_to_bv 64 a ->
  exists n, Serves mem s (execute (UTYPE (Z_to_bv 20 0, xreg 6, AUIPC)))
    (Retire_Success tt) [put_reg x6 (Z_to_bv 64 a)] [] n.
Proof.
  intros P. eexists. reads_any. eapply serves_write; [|all_done].
  rewrite <- (Z.add_0_r a) at 2. exact (add_word a 0).
Qed.
Lemma commit_offset mem s a : register_lookup x6 s = Z_to_bv 64 a ->
  exists n, Serves mem s (execute (ITYPE (Z_to_bv 12 80, xreg 6, xreg 6, ADDI)))
    (Retire_Success tt) [put_reg x6 (Z_to_bv 64 (a + 80))] [] n.
Proof. intros X. eexists. reads_any. eapply serves_write; [exact (add_word a 80)|all_done]. Qed.

(* A direct vector at an aligned RAM address survives legalization for any old vector. *)
Lemma commit_vector mem s v : InRam v -> register_lookup cur_privilege s = Machine ->
  held s 6 = Z_to_bv 64 v ->
  exists n, Serves mem s (execute (CSRReg (Z_to_bv 12 0x305, xreg 6, xreg 0, CSRRW)))
    (Retire_Success tt) [put_reg mtvec (Z_to_bv 64 v)] [] n.
Proof.
  intros [R D] M X. apply (pmp_write_csr _ _ _ 6 _ _ ltac:(lia) X).
  assert (E : _get_Mtvec_Mode (Z_to_bv 64 v) = Z_to_bv 2 0).
  { apply bv_eq. change (bv_unsigned (bv_extract 0 2 (Z_to_bv 64 v)) = 0).
    rewrite bv_extract_0_unsigned, word_value by (unfold Word; lia). exact D. }
  assert (L : forall old, legalize_tvec old (Z_to_bv 64 v) plat_mtvec_direct_mode_supported
      plat_mtvec_direct_base_alignment_exp plat_mtvec_vectored_mode_supported
      plat_mtvec_vectored_base_alignment_exp = Ret (Z_to_bv 64 v)).
  { intros old. unfold legalize_tvec, Mk_Mtvec. rewrite E.
    change (trapVectorMode_forwards (Z_to_bv 2 0)) with TV_Direct.
    cbv beta iota delta [Defs.bind iMon_bind returnM Defs.returnm plat_mtvec_direct_mode_supported].
    rewrite E. reflexivity. }
  eexists. do 3 reads_any. rewrite L. eapply serves_write; [reflexivity|]. reads_any. all_done.
Qed.

(* Copy ra to t1 or the completed configuration to t0. *)
Lemma commit_copy mem s d r v : d = 6 \/ d = 5 -> 0 <= r < 32 -> held s r = Z_to_bv 64 v ->
  exists n, Serves mem s (execute (ITYPE (Z_to_bv 12 0, xreg r, xreg d, ADDI)))
    (Retire_Success tt) [put_reg (gpr d) (Z_to_bv 64 v)] [] n.
Proof.
  intros D R V. destruct (pmp_source mem s r R) as [m X]. rewrite V in X.
  pose proof (add_word v 0) as A. rewrite Z.add_0_r in A.
  destruct D as [->| ->]; eexists; (eapply serves_as;
    [cbn [execute]; unfold execute_ITYPE; cbv iota; within X; eapply serves_write; [exact A|all_done]
    | reflexivity ..]).
Qed.

(* LUI and the signed low immediate form the two distinct unshifted values. *)
Lemma commit_upper mem s h : h = 2 \/ h = 0x19192 ->
  exists n, Serves mem s (execute (UTYPE (Z_to_bv 20 h, xreg 7, LUI)))
    (Retire_Success tt) [put_reg x7 (Z_to_bv 64 (h * 4096))] [] n.
Proof. intros [->| ->]; eexists; (eapply serves_write; [apply bv_eq; reflexivity|all_done]). Qed.
Lemma commit_low mem s v : register_lookup x7 s = Z_to_bv 64 v ->
  exists n, Serves mem s (execute (ITYPE (Z_to_bv 12 (-1251), xreg 7, xreg 7, ADDI)))
    (Retire_Success tt) [put_reg x7 (Z_to_bv 64 (v - 1251))] [] n.
Proof. intros X. eexists. reads_any. eapply serves_write; [exact (add_word v (-1251))|all_done]. Qed.
Lemma commit_shift mem s v d : (v = 0x1b1d /\ d = 16) \/ (v = 0x19191b1d /\ d = 32) ->
  register_lookup x7 s = Z_to_bv 64 v ->
  exists n, Serves mem s (execute (SHIFTIOP (Z_to_bv 6 d, xreg 7, xreg 7, SLLI)))
    (Retire_Success tt) [put_reg x7 (Z_to_bv 64 (v * 2 ^ d))] [] n.
Proof.
  intros [[-> ->]|[-> ->]] X; eexists; reads_any; (eapply serves_write; [apply bv_eq; reflexivity|all_done]).
Qed.
Lemma commit_number mem s v : v = 1 \/ v = 2 \/ v = 3 ->
  exists n, Serves mem s (execute (ITYPE (Z_to_bv 12 v, xreg 0, xreg 28, ADDI)))
    (Retire_Success tt) [put_reg x28 (Z_to_bv 64 v)] [] n.
Proof. intros [->|[->| ->]]; eexists; (eapply serves_write; [apply bv_eq; reflexivity|all_done]). Qed.

(* Both equality tests compare all 64 bits. The last test uses pmp_compare for BNE. *)
Lemma commit_equal mem s a d : d = 36 \/ d = 24 -> InRam (a + d) -> register_lookup PC s = Z_to_bv 64 a ->
  exists n, Serves mem s (execute (BTYPE (Z_to_bv 13 d, xreg 28, xreg 5, BEQ))) (Retire_Success tt)
    (if eq_vec (n := 64) (held s 5) (held s 28) then [put_reg nextPC (Z_to_bv 64 (a + d))] else []) [] n.
Proof.
  intros D A P. destruct (eq_vec (n := 64) (held s 5) (held s 28)) eqn:E; eexists; do 2 reads_any;
    restated (if eq_vec (n := 64) (held s 5) (held s 28) then
      Defs.bind (Defs.read_reg PC) (fun pc => jump_to (add_vec (n := 64) pc (sign_extend' (n := 13) 64
        (Z_to_bv 13 d)))) else Ret (Retire_Success tt)); rewrite E.
  - reads_any. apply performs_serves. apply (jump_performs mem s (a + d) _ A).
    destruct D as [->| ->]; exact (add_word a _).
  - all_done.
Qed.

(* The link points to the marker write. *)
Lemma commit_link mem s a : InRam (a + 16) -> register_lookup PC s = Z_to_bv 64 a ->
  register_lookup nextPC s = Z_to_bv 64 (a + 4) ->
  exists n, Serves mem s (execute (JAL (Z_to_bv 21 16, xreg 1))) (Retire_Success tt)
    [put_reg nextPC (Z_to_bv 64 (a + 16)); put_reg x1 (Z_to_bv 64 (a + 4))] [] n.
Proof.
  intros R P N. pose proof (performs_serves _ _ _ _ _ _ _ (jump_performs mem s _ _ R (add_word a 16))) as J.
  change (Z_to_bv 64 16) with (sign_extend' (n := 21) 64 (Z_to_bv 21 16)) in J.
  eexists. eapply serves_as; [do 2 reads_any; within J; eapply serves_write; [reflexivity|all_done] | reflexivity ..].
Qed.

(* JALR clears bit zero of t1. Only alignment matters, even outside RAM. *)
Lemma commit_return mem s ra : Word ra -> ra mod 4 = 0 -> register_lookup x6 s = Z_to_bv 64 ra ->
  exists n, Serves mem s (execute (JALR (Z_to_bv 12 0, xreg 6, xreg 0))) (Retire_Success tt)
    [put_reg nextPC (Z_to_bv 64 ra)] [] n.
Proof.
  intros V D X. pose proof (add_word ra 0) as A. rewrite Z.add_0_r in A.
  assert (B : update_vec_dec (a := 64) (Z_to_bv 64 ra) 0 ('b"0") = Z_to_bv 64 ra).
  { apply bv_eq. change (bv_unsigned (bv_concat 64 (bv_extract 1 63 (Z_to_bv 64 ra))
      (bv_concat 1 (Z_to_bv 1 0) (bv_extract 0 0 (Z_to_bv 64 ra)))) = bv_unsigned (Z_to_bv 64 ra)).
    rewrite !concat_sum, bv_extract_0_unsigned, bv_extract_unsigned, word_value, Z.shiftr_div_pow2
      by first [exact V|reflexivity|discriminate].
    change (bv_wrap 63 (ra / 2) * 2 + (0 * 1 + ra mod 1) = ra).
    unfold Word in V. rewrite Z.mod_1_r, bv_wrap_small.
    - Z.to_euclidean_division_equations; lia.
    - change (bv_modulus 63) with 9223372036854775808. lia. }
  eexists. do 2 reads_any.
  restated (Defs.bind (jump_to (update_vec_dec (a := 64) (add_vec (n := 64) (Z_to_bv 64 ra) (Z_to_bv 64 0))
    0 ('b"0"))) (fun x => match x with Retire_Success tt => Ret (Retire_Success tt) | other => returnM other end)).
  rewrite A, B. unfold jump_to. rewrite !(aligned_bits ra) by auto. eapply serves_write; [reflexivity|all_done].
Qed.

Print Assumptions commit_private.
Print Assumptions commit_mark.
Print Assumptions commit_pc.
Print Assumptions commit_offset.
Print Assumptions commit_vector.
Print Assumptions commit_copy.
Print Assumptions commit_upper.
Print Assumptions commit_low.
Print Assumptions commit_shift.
Print Assumptions commit_number.
Print Assumptions commit_equal.
Print Assumptions commit_link.
Print Assumptions commit_return.
