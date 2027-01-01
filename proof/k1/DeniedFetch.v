(* K1.11. A lock can deny an aligned Machine fetch. The call then takes a trap without touching the bus. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K11 Require Import Shared.
From K1 Require Import Rights Slots Masked Unlocked CommitSteps MachineException.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition fetch_denied s a :=
  result_in s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) Machine) =
    Some (inl (Some (E_Fetch_Access_Fault tt))).
Lemma fetch_cases : forall s a, InRam a -> may_fetch s a \/ fetch_denied s a.
Proof.
  intros s a R. unfold may_fetch, fetch_denied, pmpCheck.
  change (sys_pmp_count =? 0) with false. cbv iota zeta.
  set (body := fun (i : Z) (_ : unit) => _).
  (* A miss continues the search. A match returns either permission or a fetch access fault. *)
  assert (forall n i, result_in s (Defs.foreach_ZM_up' i 15 1 n tt body) = Some (inl tt) \/
    result_in s (Defs.foreach_ZM_up' i 15 1 n tt body) = Some (inr (inl None)) \/
    result_in s (Defs.foreach_ZM_up' i 15 1 n tt body) = Some (inr (inl (Some (E_Fetch_Access_Fault tt)))))
    as Scan.
  { induction n as [|n IH]; intros i; cbn [Defs.foreach_ZM_up'];
      destruct (i <=? 15); try (left; reflexivity).
    rewrite result_bind. unfold body. cbv beta.
    set (prev := if i >? 0 then slot_value s (i - 1) else zeros' 64).
    rewrite result_step with (v := prev) by (unfold prev; destruct (i >? 0); reflexivity).
    rewrite result_step with (v := register_lookup pmpcfg_n s) by reflexivity.
    rewrite result_step with (v := slot_value s i) by reflexivity.
    destruct (no_partial a (slot_byte s i) (slot_value s i) prev R) as (m & X & P).
    unfold slot_byte in X. rewrite X. destruct m; [apply IH | contradiction |].
    cbn. destruct (eq_vec _ _); [| destruct (_ && _)]; auto. }
  rewrite !result_catch. unfold Defs.bind0. rewrite !result_bind.
  change (sys_pmp_count - 1) with 15. unfold Defs.foreach_ZM_up.
  change (S (Z.abs_nat (0 - 15))) with 16%nat.
  destruct (Scan 16%nat 0) as [-> | [-> | ->]]; [left | left | right]; reflexivity.
Qed.

Local Ltac commit_to_check t :=
  eval lazy head beta iota zeta delta -[matching_pma_region is_aligned_paddr pmpCheck add_vec_int eq_vec] in t.

(* The fault is raised before a memory read, so it needs no premise about the word in RAM. *)
Lemma denied_no_bus mem s a : Masked s a -> InRam a -> fetch_denied s a ->
  exists ctx n, Serves mem s (fetch tt) (F_Error ctx) [] [] n.
Proof.
  intros [P M I A R H E T] B D. pose proof (fetchable a B) as F.
  destruct (result_serves mem _ _ _ D) as [k G]. set (pc := Z_to_bv 64 a) in *.
  eexists _, _. eapply serves_as.
  do 3 reads PC. rewrite (even _ F). reads PC. rewrite (aligned_bit _ F).
  reads PC. rewrite (virtual_aligned _ F).
  do 2 reads PC. reads_any. reads cur_privilege. do 3 reads_any. reads cur_privilege. reads pma_regions.
  change (bits_of_virtaddr (Virtaddr pc)) with pc. rewrite extend_word.
  head_as commit_to_check. rewrite (main_memory _ F). head_as commit_to_check.
  rewrite (physical_aligned _ F). head_as commit_to_check.
  change (add_vec_int (bits_of_physaddr (Physaddr pc)) (0 * 4)) with (add_vec_int (a := 64) pc 0).
  rewrite (first_part _ F). within G.
  head_as ltac:(fun t => eval lazy head beta iota zeta delta -[generic_eq] in t).
  unfold generic_eq. rewrite bool_decide_true by reflexivity. reads_any. all_done.
  all: reflexivity.
Qed.

(* With interrupts masked the fault reaches the active hart's postlude. *)
Lemma denied_active mem s a i : Masked s a -> InRam a -> fetch_denied s a ->
  exists ctx n, Serves mem s (run_hart_active i) (Step_Fetch_Failure ctx) [] [] n.
Proof.
  intros M B D. destruct (denied_no_bus mem s a M B D) as (ctx & n & F).
  destruct M as [P M I A R H E T]. destruct (result_serves mem _ _ _ (nothing_taken s I)) as [d N].
  exists ctx. eexists. eapply serves_as.
  do 2 reads cur_privilege. within N. reads cur_privilege. reads PC. do 2 reads cur_privilege.
  reads_any. rewrite I. head_as to_call. within F. all_done.
  all: reflexivity.
Qed.

(* Neither the clock nor the start of try_step changes the PMP decision, mtvec or mscratch. *)
Theorem denied_call mem s a i c v : Masked s a -> InRam a -> fetch_denied s a -> clocked c ->
  InRam v -> register_lookup mtvec s = Z_to_bv 64 v ->
  exists t es, serve_run mem (updated c s) (try_step i false) = Some (false, t, es) /\
    buses es = [] /\ Masked t v /\ register_lookup mtvec t = Z_to_bv 64 v /\ commit_kept s t.
Proof.
  intros M B D C R V.
  destruct (commit_active mem s a i c M C) as (o & Mo & F & Done).
  pose proof (commit_kept_frame _ _ F) as K.
  assert (G : fetch_denied o a).
  { destruct (later_unused s o (Physaddr (Z_to_bv 64 a)) 4 ExecuteOp Machine) as (x & X & Y).
    - intros j _. destruct K as [[U W] _]. rewrite U, W. split; reflexivity.
    - unfold fetch_denied in *. cbn [access_of] in X, Y. rewrite D in X. rewrite Y, X. reflexivity. }
  destruct (denied_active mem o a i Mo B G) as (ctx & n & N).
  destruct (commit_fault mem o a v ctx Mo R) as (ws & k & P & T & L & J).
  { rewrite F by (cbn; intuition discriminate). exact V. }
  destruct (Done _ _ _ (serves_bind _ _ _ after_active _ _ _ _ _ _ _ _ N P)) as (es & X & Y & _).
  exists (updated ws o), es. split; [exact X |]. split; [exact Y |]. split; [exact T |]. split; [exact L |].
  exact (commit_kept_trans _ _ _ K J).
Qed.

Print Assumptions fetch_cases.
Print Assumptions denied_no_bus.
Print Assumptions denied_active.
Print Assumptions denied_call.
