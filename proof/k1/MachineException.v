(* K1.11. The Machine trap taken after a failed fetch or an injected exception. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K1 Require Import Slots Masked.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition commit_inject mem s e :=
  match serve_run mem s (after_active (Step_Fetch_Failure e)) with
  | Some (false, t, _) => Some t | _ => None end.
Definition commit_pmp s t := register_lookup pmpcfg_n t = register_lookup pmpcfg_n s /\
  register_lookup pmpaddr_n t = register_lookup pmpaddr_n s.
Definition commit_kept s t := commit_pmp s t /\ register_lookup mscratch t = register_lookup mscratch s.

(* Ordinary bookkeeping preserves both vectors and the marker. The same equalities compose across calls. *)
Lemma commit_kept_frame s t : frame s t bookkept -> commit_kept s t.
Proof. intros F. repeat split; apply F; cbn; intuition discriminate. Qed.

Lemma commit_kept_trans s t u : commit_kept s t -> commit_kept t u -> commit_kept s u.
Proof. intros [[C A] M] [[D B] N]. repeat split; congruence. Qed.

(* After clearing MIE the model writes MPP, MPV and GVA. None of those fields covers bit 3. *)
Lemma commit_trap_mie (w : bv 64) (p : bv 2) (v g : bv 1) :
  let a := update_subrange_vec_dec (n := 64) w 3 3 (Z_to_bv 1 0) in
  let b := update_subrange_vec_dec (n := 64) a 12 11 p in
  let c := update_subrange_vec_dec (n := 64) b 39 39 v in
  _get_Mstatus_MIE (update_subrange_vec_dec (n := 64) c 38 38 g) = Z_to_bv 1 0.
Proof.
  intros a b c.
  change (bv_extract 3 1 (bv_concat 64 (bv_extract 39 25 c) (bv_concat 39 g (bv_extract 0 38 c))) = Z_to_bv 1 0).
  unfold c. change (update_subrange_vec_dec (n := 64) b 39 39 v) with
    (bv_concat 64 (bv_extract 40 24 b) (bv_concat 40 v (bv_extract 0 39 b))).
  unfold b. change (update_subrange_vec_dec (n := 64) a 12 11 p) with
    (bv_concat 64 (bv_extract 13 51 a) (bv_concat 13 p (bv_extract 0 11 a))).
  unfold a. change (update_subrange_vec_dec (n := 64) w 3 3 (Z_to_bv 1 0)) with
    (bv_concat 64 (bv_extract 4 60 w) (bv_concat 4 (Z_to_bv 1 0) (bv_extract 0 3 w))).
  apply bv_eq.
  repeat first [rewrite bv_extract_unsigned | rewrite concat_sum by reflexivity].
  rewrite !Z_to_bv_unsigned, !Z.shiftr_div_pow2 by discriminate.
  unfold bv_wrap.
  repeat match goal with
  | |- context [bv_modulus ?n] => let d := eval compute in (bv_modulus n) in change (bv_modulus n) with d
  | |- context [2 ^ ?n] => let d := eval compute in (2 ^ n) in change (2 ^ n) with d
  end. Z.to_euclidean_division_equations. lia.
Qed.

(* No exception case makes a bus access or writes a register when the trap event is generated. *)
Lemma commit_trap_event mem s ctx : exists n, Serves mem s (generate_trap_event (Exception ctx)) tt [] [] n.
Proof.
  apply result_serves. destruct ctx as [c g v v2 i d ext]. destruct c; try reflexivity;
    repeat match goal with u : unit |- _ => destruct u end; reflexivity.
Qed.

(* Delegation cannot lower the privilege of a Machine exception. *)
Lemma commit_delegate mem s cause : exists n, Serves mem s (exception_delegatee cause Machine) Machine [] [] n.
Proof.
  apply result_serves. unfold exception_delegatee, Defs.and_boolM.
  repeat (erewrite result_step by reflexivity).
  rewrite result_bind. erewrite result_step by reflexivity.
  destruct (bit_to_bool (access_vec_dec (register_lookup hedeleg s) _)); reflexivity.
Qed.

Local Ltac commit_to_vector t :=
  eval lazy head beta iota zeta delta -[exception_delegatee generate_trap_event tvec_addr] in t.

(* Use the same postlude in the injected case and after a real fetch fault. *)
Lemma commit_fault mem s a v ctx : Masked s a -> InRam v -> register_lookup mtvec s = Z_to_bv 64 v ->
  exists ws n, Serves mem s (after_active (Step_Fetch_Failure ctx)) false ws [] n /\
    Masked (updated ws s) v /\ register_lookup mtvec (updated ws s) = Z_to_bv 64 v /\ commit_kept s (updated ws s).
Proof.
  intros [P M I A R H E T] [B D] V.
  destruct (commit_trap_event mem s ctx) as [n N].
  destruct (commit_delegate mem s (ExceptionContext_trap ctx)) as [k G].
  eexists _, _. split.
  - eapply serves_as; [do 2 reads_any; head_as commit_to_vector; within G; head_as commit_to_vector; within N
      | reflexivity ..].
    repeat first [reads_any | eapply serves_write; [reflexivity |]].
    rewrite direct_vector by (rewrite word_value by (unfold Word; lia); exact D).
    repeat first [reads_any | eapply serves_write; [reflexivity |]]. all_done.
  - cbn [updated List.fold_left projT1 projT2 put_reg List.app].
    repeat split; try looked_up.
    repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity].
    apply commit_trap_mie.
Qed.

Theorem machine_exception : forall mem s a v e, Masked s a -> InRam v -> register_lookup mtvec s = Z_to_bv 64 v ->
  exists t, commit_inject mem s e = Some t /\ Masked t v /\ register_lookup mtvec t = Z_to_bv 64 v /\ commit_kept s t.
Proof.
  intros mem s a v e M R V.
  destruct (commit_fault mem s a v e M R V) as (ws & n & (es & X & _) & T).
  exists (updated ws s). unfold commit_inject. rewrite X. split; [reflexivity | exact T].
Qed.

Print Assumptions commit_kept_frame.
Print Assumptions commit_kept_trans.
Print Assumptions commit_trap_mie.
Print Assumptions commit_trap_event.
Print Assumptions commit_delegate.
Print Assumptions commit_fault.
Print Assumptions machine_exception.
