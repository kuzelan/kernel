(* K1.9. The first entry that shares a byte decides, also for a list that is wrong for every role. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
From K1 Require Import Address Region Disjoint Napot Representable Rights Decoder Slots Readback.
Import ListNotations.
Local Open Scope N_scope.

Definition covers_access (e : Extent) (a n : N) : bool :=
  (extent_start e <=? a) && (a + n <=? extent_end e).
Fixpoint list_allows (asked : list Setting) (machine : bool) (op : AccessKind) (a n : N) : bool :=
  match asked with
  | [] => machine
  | Inactive :: rest => list_allows rest machine op a n
  | Opens e rd wr ex :: rest =>
      if share_byte e (extent a n) then
        covers_access e a n && (machine || match op with ReadOp => rd | WriteOp => wr | ExecuteOp => ex end)
      else list_allows rest machine op a n
  end.
Definition fault_for (op : AccessKind) : ExceptionType :=
  match op with
  | ReadOp => E_Load_Access_Fault tt
  | WriteOp => E_SAMO_Access_Fault tt
  | ExecuteOp => E_Fetch_Access_Fault tt
  end.

Local Open Scope Z_scope.
Definition reads_as (s : regstate) (asked : list Setting) : Prop :=
  readback_matches asked (register_lookup pmpcfg_n s) (register_lookup pmpaddr_n s) = true.

(* The tables start at slot 0. The other registers keep the model's initial values. *)
Definition slot_vectors (l : list (Z * Z)) :=
  holding (map (fun '(i, (c, v)) => (Z.of_nat i, c, v)) (List.combine (seq 0 (length l)) l)).
Definition pmp_state (l : list (Z * Z)) : regstate :=
  let '(c, v) := slot_vectors l in register_set pmpcfg_n c (register_set pmpaddr_n v init_regstate).
Definition pmp_answer s a n op priv : option bool :=
  match result_in s (pmpCheck (Physaddr (Z_to_bv 64 a)) n (access_of op) priv) with
  | Some (inl None) => Some true
  | Some (inl (Some e)) =>
      match op, e with
      | ReadOp, E_Load_Access_Fault _ | WriteOp, E_SAMO_Access_Fault _ | ExecuteOp, E_Fetch_Access_Fault _ =>
          Some false
      | _, _ => None
      end
  | _ => None
  end.

(* The settings and the two register values for each are given by hand. Check the comparison too. *)
Theorem priority_answers :
  let code := (Opens (extent 0x80010000 4096) true false true, (0x1d, 0x200041ff)) in
  let data := (Opens (extent 0x80011000 4096) true true false, (0x1b, 0x200045ff)) in
  let wide := (Opens (extent 0x80010000 8192) true true false, (0x1b, 0x200043ff)) in
  let tiny := (Opens (extent 0x80011008 8) true true false, (0x1b, 0x20004402)) in
  let low := (Opens (extent 0 8) true false false, (0x19, 0)) in
  let cases :=
    [([code; data], 0x80010000, 4, ExecuteOp, User); ([code; data], 0x80010000, 8, WriteOp, User);
     ([wide; code; data], 0x80010000, 4, ExecuteOp, User); ([wide; code; data], 0x80010000, 8, WriteOp, User);
     ([code; data; wide], 0x80010000, 4, ExecuteOp, User); ([code; data; wide], 0x80010000, 8, WriteOp, User);
     ([tiny; data], 0x80011004, 8, WriteOp, User); ([tiny; data], 0x80011004, 8, WriteOp, Machine);
     ([code; data], 0x80010000, 8, WriteOp, Machine); ([(Inactive, (3, 1)); data], 0x80011000, 4096, WriteOp, User);
     ([data], 0x80010000, 1, ReadOp, User); ([], 0x80010000, 4, ExecuteOp, User);
     ([], 0x80010000, 4, ExecuteOp, Machine); ([low], 2 ^ 64 - 4, 8, ReadOp, Machine)] in
  let fixed := [Some true; Some false; Some false; Some true; Some true; Some false; Some false;
                Some false; Some true; Some true; Some false; Some false; Some true; Some true] in
  (map (fun '(l, a, n, op, priv) => pmp_answer (pmp_state (map snd l)) a n op priv) cases,
   map (fun '(l, a, n, op, priv) =>
     let '(c, v) := slot_vectors (map snd l) in
     if readback_matches (map fst l) c v then
       Some (list_allows (map fst l) (generic_eq priv Machine) op (Z.to_N a) (Z.to_N n))
     else None) cases) = (fixed, fixed).
Proof. vm_compute. reflexivity. Qed.

(* A nonempty access fits exactly when all its bytes are in the extent. *)
Lemma covers_bytes e a n : (0 < n)%N ->
  (covers_access e a n = true <-> forall j, (j < n)%N -> in_extent e (a + j)).
Proof.
  unfold covers_access, extent_end, in_extent. rewrite andb_true_iff, !N.leb_le.
  intros N. split; [intros H j J; lia | intros H]. pose proof (H 0%N N). specialize (H (n - 1)%N). lia.
Qed.

(* A NAPOT entry matches fully if it covers the access and partially if it shares only some bytes. *)
Lemma described_match v e c p width previous : Describes v e -> napot_mode c -> 1 <= width <= 4096 ->
  let a := address_value p in let n := Z.to_N width in
  pmpMatchAddr p (to_bits 64 width) c v previous =
    Interface.Ret (if share_byte e (extent a n) then
      if covers_access e a n then PMP_Match else PMP_PartialMatch
    else PMP_NoMatch).
Proof.
  intros D C W a n.
  assert (U : Z.to_N (uint (to_bits 64 width)) = n).
  { unfold to_bits. rewrite get_slice_int_eta.
    change (Z.to_N (Z.of_N (Z.to_N (bv_unsigned (bv_extract 0 64 (Z_to_bv 64 width))))) = n).
    rewrite N2Z.id, bv_extract_0_unsigned, Z_to_bv_small, bv_wrap_small
      by (change (bv_modulus _) with (2 ^ 64); lia). reflexivity. }
  assert (N : (0 < n)%N) by (unfold n; lia).
  destruct (D c p (to_bits 64 width) previous C ltac:(rewrite U; exact N)) as (m & -> & M & O).
  rewrite U in M, O. fold a in M, O. rewrite <- covers_bytes in M by exact N. f_equal.
  destruct (share_byte e (extent a n)) eqn:S.
  - apply share_exact in S as (b & B & I). change (a <= b < a + n)%N in I.
    assert (P : m <> PMP_NoMatch).
    { intros H. apply O with (j := (b - a)%N) in H; [| lia].
      replace (a + (b - a))%N with b in H by lia. contradiction. }
    destruct (covers_access e a n); [apply M; reflexivity |].
    destruct m; [contradiction | reflexivity | discriminate (proj1 M eq_refl)].
  - apply O. intros j J B. apply Bool.not_true_iff_false in S. apply S, share_exact.
    exists (a + j)%N. split; [exact B | change (a <= a + j < a + n)%N; lia].
Qed.

(* The first entry sharing a byte decides. If none does, only Machine passes. *)
Theorem priority_exact :
  forall asked s p width op priv, reads_as s asked -> 1 <= width <= 4096 ->
    result_in s (pmpCheck p width (access_of op) priv) =
      Some (inl (if list_allows asked (generic_eq priv Machine) op (address_value p) (Z.to_N width)
                 then None else Some (fault_for op))).
Proof.
  intros asked s p width op priv R W. apply readback_exact in R as [L H]. change sys_pmp_count with 16 in L, H.
  unfold pmpCheck. change (sys_pmp_count =? 0) with false. cbv iota zeta.
  change (sys_pmp_count - 1) with 15. unfold Defs.foreach_ZM_up. change (S (Z.abs_nat (0 - 15))) with 16%nat.
  set (body := fun (i : Z) (_ : unit) => _).
  set (last := if generic_eq priv Machine then _ else _).
  (* At slot i, only the settings from i onwards remain to be checked. *)
  enough (G : forall n i, 0 <= i -> i + Z.of_nat n = 16 ->
    result_in s (Defs.catch_early_return (Defs.bind0 (Defs.foreach_ZM_up' i 15 1 n tt body) last)) =
    Some (inl (if list_allows (skipn (Z.to_nat i) asked) (generic_eq priv Machine) op (address_value p) (Z.to_N width)
               then None else Some (fault_for op)))) by exact (G 16%nat 0 ltac:(lia) eq_refl).
  induction n as [| n IH]; intros i I E; rewrite result_catch; unfold Defs.bind0; rewrite result_bind.
  - rewrite skipn_all2 by lia. cbn [Defs.foreach_ZM_up']. rewrite (proj2 (Z.leb_gt i 15) ltac:(lia)).
    unfold last. cbn [list_allows]. destruct (generic_eq priv Machine), op; reflexivity.
  - specialize (IH (i + 1) ltac:(lia) ltac:(lia)). rewrite result_catch in IH. unfold Defs.bind0 in IH.
    rewrite result_bind in IH. replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat in IH by lia.
    rewrite <- skipn_skipn in IH. specialize (H i ltac:(lia)). unfold asked_at in H.
    rewrite <- (Nat.add_0_r (Z.to_nat i)), <- nth_skipn in H.
    cbn [Defs.foreach_ZM_up']. rewrite (proj2 (Z.leb_le i 15) ltac:(lia)), result_bind.
    unfold body at 1. cbv beta. rewrite result_bind.
    lazymatch goal with |- context [match result_in s ?m with _ => _ end] =>
      assert (exists v, result_in s m = Some (inl v)) as [v ->] by (destruct (i >? 0); eexists; reflexivity) end.
    assert (C : result_in s (Defs.liftR (R := option ExceptionType) (E := exception) (Defs.read_reg pmpcfg_n)) =
      Some (inl (register_lookup pmpcfg_n s))) by reflexivity.
    assert (A : result_in s (Defs.liftR (R := option ExceptionType) (pmpReadAddrReg i)) =
      Some (inl (vec_access_dec (register_lookup pmpaddr_n s) i))) by reflexivity.
    rewrite result_bind, C, result_bind, A, result_bind. clear C A.
    destruct (skipn (Z.to_nat i) asked) as [| [| e rd wr ex] xs].
    1,2: destruct H as (_ & _ & O); rewrite (off_unmatched _ _ _ _ _ O); exact IH.
    destruct H as (C & A & _ & D & X). destruct (legal_mode _ C) as [U _].
    rewrite (described_match _ _ _ _ _ _ D A W). cbn [list_allows].
    destruct (share_byte e _); [| exact IH].
    destruct (covers_access e _ _); [| destruct op; reflexivity].
    cbv iota beta zeta. rewrite X, U. destruct op; [destruct rd | destruct wr | destruct ex];
      destruct (generic_eq priv Machine); reflexivity.
Qed.

Print Assumptions priority_answers.
Print Assumptions covers_bytes.
Print Assumptions described_match.
Print Assumptions priority_exact.
