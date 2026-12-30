(* K1.8. One call in Machine mode with MIE clear executes the instruction at the PC. All other bits of mstatus, the
   pending and enabled interrupts and the counters may be anything, and the PMP registers anything that allows the
   fetch. The conditions on the instruction are those of masked_call. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access.
From K11 Require Import Shared.
From K1 Require Import Rights Slots.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* A program that only reads registers does the same in the relation of K0.9. *)
Lemma result_serves {A} mem s (m : M A) x : result_in s m = Some (inl x) -> exists n, Serves mem s m x [] [] n.
Proof.
  induction m as [y | T o k IH]; cbn [result_in].
  - intros [= ->]. exists 0%nat. apply performs_serves, performs_done. reflexivity.
  - destruct o; try discriminate; intros H; destruct (IH _ H) as (n & es & E & W & B & L).
    exists (S n). eexists (IEvent (RegRead _ _) _ :: es). cbn [serve_run serve respond answer]. rewrite E.
    repeat split; [exact W | exact B | cbn; congruence].
Qed.

(* What the model's check of the fetch of four bytes at a answers in Machine mode. It uses only the PMP registers. *)
Definition may_fetch (s : regstate) (a : Z) : Prop :=
  result_in s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) Machine) = Some (inl None).
Lemma fetch_same s t a : register_lookup pmpcfg_n t = register_lookup pmpcfg_n s ->
  register_lookup pmpaddr_n t = register_lookup pmpaddr_n s -> may_fetch s a -> may_fetch t a.
Proof.
  unfold may_fetch. intros C A M.
  destruct (later_unused s t (Physaddr (Z_to_bv 64 a)) 4 ExecuteOp Machine) as (x & X & Y);
    [intros i _; rewrite C, A; split; reflexivity |].
  cbn [access_of] in X, Y. rewrite M in X. rewrite Y, X. reflexivity.
Qed.
(* What a call needs from the registers so that Machine mode executes the instruction at a, besides may_fetch. The
   others may hold anything. *)
Record Masked (s : regstate) (a : Z) : Prop := {
  masked_pc : register_lookup PC s = Z_to_bv 64 a;
  masked_mode : register_lookup cur_privilege s = Machine;
  masked_mie : _get_Mstatus_MIE (register_lookup mstatus s) = Z_to_bv 1 0;
  masked_active : register_lookup hart_state s = HART_ACTIVE tt;
  masked_map : register_lookup pma_regions s = k03_regions;
  masked_host : register_lookup htif_tohost_base s = None;
  masked_pad : register_lookup elp s = Z_to_bv 1 0;
  masked_trigger : register_lookup written_trigger_index s = None
}.
Local Ltac unmask H := destruct H as [Hp Hm Hi Ha Hr Hh He Ht].
(* A read of a register, whose value is looked up. The files after this one use the last two as well. *)
Ltac looked_up := cbn [updated List.fold_left List.app projT1 projT2 put_reg];
  repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity];
  first [eassumption | reflexivity].
Ltac reads_any := eapply serves_read; [looked_up |].
Ltac all_done := apply performs_serves, performs_done; reflexivity.

(* The interrupt decision with MIE clear. *)
Lemma result_step {E A B} s (m : Defs.monad E A) (f : A -> Defs.monad E B) v :
  result_in s m = Some (inl v) -> result_in s (Defs.bind m f) = result_in s (f v).
Proof. intros H. rewrite result_bind, H. reflexivity. Qed.
Local Ltac read_answer := erewrite result_step by reflexivity.
Lemma nothing_taken s : _get_Mstatus_MIE (register_lookup mstatus s) = Z_to_bv 1 0 ->
  result_in s (dispatchInterrupt Machine) = Some (inl None).
Proof.
  intros H. unfold dispatchInterrupt. rewrite result_bind. unfold getPendingSet. read_answer.
  destruct (eq_vec (register_lookup mie s) (zeros' 64)); [reflexivity |].
  do 6 read_answer. cbv zeta.
  rewrite result_step with (v := false).
  - do 2 read_answer. reflexivity.
  - transitivity (Some (inl (B := exception) (eq_vec (_get_Mstatus_MIE (register_lookup mstatus s)) ('b"1") ||
      false)%bool)).
    + unfold Defs.or_boolM, Defs.and_boolM. read_answer. rewrite H. reflexivity.
    + rewrite H. reflexivity.
Qed.

Local Ltac to_access t := eval lazy head beta iota zeta delta -[matching_pma_region is_aligned_paddr pmpCheck
  add_vec_int isRVC update_subrange_vec_dec Z.geb eq_vec] in t.
Lemma masked_fetch mem s a w inst n : Masked s a -> InRam a -> Encodes w inst -> read_le32 mem a = w ->
  Serves mem s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) Machine) None [] [] n ->
  exists k, Serves mem s (fetch tt) (F_Base (Z_to_bv 32 w)) [] [bus_event a (Z_to_bv 32 w)] k.
Proof.
  intros S R [Up Lo _] L G. pose proof (fetchable a R) as F. unmask S. set (pc := Z_to_bv 64 a) in *. eexists.
  eapply serves_as;
    [ do 3 reads PC; rewrite (even _ F); reads PC; rewrite (aligned_bit _ F); reads PC; rewrite (virtual_aligned _ F);
      do 2 reads PC; reads_any; reads cur_privilege; do 3 reads_any; reads cur_privilege;
      reads pma_regions; change (bits_of_virtaddr (Virtaddr pc)) with pc; rewrite extend_word;
      head_as to_access; rewrite (main_memory _ F); head_as to_access; rewrite (physical_aligned _ F);
        head_as to_access;
      change (add_vec_int (bits_of_physaddr (Physaddr pc)) (0 * 4)) with (add_vec_int (a := 64) pc 0);
      rewrite (first_part _ F); within G; reads_any; head_as to_range;
      lazymatch goal with |- context [if ?c then false else ?e] =>
        replace (if c then false else e) with false by (destruct c; [reflexivity | symmetry; exact (not_device _ F)])
          end;
      reads htif_tohost_base; head_as to_head; eapply serves_fetch; [exact R | exact L |]; head_as to_access;
      lazymatch goal with |- context [isRVC (subrange_vec_dec ?v 15 0)] =>
        replace v with (Z_to_bv 32 w) by (symmetry; exact Up) end;
      lazymatch goal with |- context [isRVC ?v] =>
        replace (isRVC v) with (Ret false : M bool) by (symmetry; exact Lo) end;
      all_done
    | reflexivity ..].
Qed.
Local Ltac to_execute t :=
  eval lazy head beta iota zeta delta -[fetch ext_decode execute dispatchInterrupt eq_vec] in t.
Lemma masked_acts mem s a w inst index ws bs n : Masked s a -> InRam a -> Encodes w inst -> read_le32 mem a = w ->
  may_fetch s a ->
  Serves mem (updated [put_reg nextPC (Z_to_bv 64 (a + 4))] s) (execute inst) (Retire_Success tt) ws bs n ->
  exists k, Serves mem s (run_hart_active index) (Step_Execute (Retire_Success tt, info true w inst))
    (put_reg nextPC (Z_to_bv 64 (a + 4)) :: ws) (bus_event a (Z_to_bv 32 w) :: bs) k.
Proof.
  intros S R E L G Ex. destruct (result_serves mem _ _ _ G) as [c G'].
  destruct (masked_fetch mem s a w inst c S R E L G') as [f Fe]. destruct E as [_ _ D].
  unmask S. destruct (result_serves mem _ _ _ (nothing_taken s Hi)) as [d I]. eexists.
  eapply serves_as;
    [ do 2 reads cur_privilege; within I; reads cur_privilege; reads PC; do 2 reads cur_privilege; reads_any;
      rewrite Hi; head_as to_execute; within Fe; reads PC; reads cur_privilege; reads PC; reads cur_privilege;
        head_as to_execute;
      lazymatch goal with |- context [ext_decode ?v] =>
        replace (ext_decode v) with (Ret inst : M instruction) by (symmetry; exact D) end;
      reads elp; reads PC; eapply serves_write; [exact (add_word a 4) |]; head_as to_execute; within Ex;
      apply performs_serves, performs_done; unfold info; rewrite extend_bits; reflexivity
    | reflexivity | rewrite ?List.app_nil_r; reflexivity | rewrite ?List.app_nil_r; reflexivity | reflexivity].
Qed.

(* Every call takes a sample of the timer into mip. K0's lemmas about calls need only_timer, and a call keeps it. *)
Definition reports_mip : M unit := Defs.bind (csr_name_map_backwards "mip") (fun c =>
  Defs.bind (read_mip IncludePlatformInterrupts) (fun w => returnM (csr_write_callback c w))).
Definition only_timer (s : regstate) : Prop :=
  register_lookup msip s = Z_to_bv 32 0 /\ exists p, register_lookup mip s = pending_word p.
Lemma samples_timer mem s : exists v n, Serves mem s (update_mip tt) tt [put_reg mip v] [] n /\
  (only_timer s -> exists p, v = pending_word p).
Proof.
  assert (exists v, (forall k, Serves mem (register_set mip v s) (if neq_vec (register_lookup mip s) v then reports_mip
    else returnM tt) tt [] [] k -> exists n, Serves mem s (update_mip tt) tt [put_reg mip v] [] n) /\
    (only_timer s -> exists p, v = pending_word p)) as (v & V & O).
  { eexists. split.
    - intros k K. eexists. do 5 reads_any. eapply serves_write; [reflexivity |]. reads_any. exact K.
    - intros [E [p P]]. exists (due s). unfold due. rewrite E, P. destruct p, (zopz0zIzJ_u _ _); apply bv_eq;
        reflexivity. }
  exists v. destruct (neq_vec _ _).
  - destruct (result_serves mem (register_set mip v s) reports_mip tt eq_refl) as [k K].
    destruct (V k K) as [n N]. exists n. split; assumption.
  - destruct (V 0%nat) as [n N]; [all_done |]. exists n. split; assumption.
Qed.
Lemma counts_or_not s : exists b, result_in s (should_inc_minstret Machine) = Some (inl b).
Proof.
  unfold should_inc_minstret, Defs.and_boolM. read_answer.
  destruct (eq_vec _ _); eexists; reflexivity.
Qed.
(* The end of a call: the PC moves on, and minstret does if the call counts. *)
Definition counts_if (b : bool) (s : regstate) : list update :=
  if b then [put_reg minstret (add_vec_int (a := 64) (register_lookup minstret s) 1)] else [].
Lemma after_retiring mem s inst w : register_lookup hart_state s = HART_ACTIVE tt ->
  register_lookup written_trigger_index s = None ->
  exists n, Serves mem s (after_active (Step_Execute (Retire_Success tt, info true w inst))) false
    (put_reg PC (register_lookup nextPC s) :: counts_if (register_lookup minstret_increment s) s ++
      [put_reg written_event_index None]) [] n.
Proof.
  intros A T. destruct (register_lookup minstret_increment s) eqn:C; eexists;
    (do 3 reads_any; eapply serves_write; [reflexivity |];
      repeat first [reads_any | eapply serves_write; [reflexivity |]]; all_done).
Qed.

(* What a call may change besides the effect of its instruction. *)
Definition bookkept : list register := [R_bitvector_64 PC; R_bitvector_64 nextPC; R_bitvector_64 mip;
  R_bitvector_64 minstret; R_bool minstret_increment; R_k03_pair_written_event_index written_event_index;
  R_bitvector_64 mcycle; R_bitvector_64 mtime].
(* The clock may write these two registers before a call. *)
Definition clocked (c : list update) : Prop :=
  forall r, In r (map (@projT1 _ _) c) -> r = R_bitvector_64 mcycle \/ r = R_bitvector_64 mtime.
(* What the instructions of the routine may write. *)
Definition touched : list register :=
  [R_bitvector_64 nextPC; R_bitvector_64 x5; R_bitvector_64 x6; R_bitvector_64 x7; R_vector_64_bitvector_8 pmpcfg_n;
   R_vector_64_bitvector_64 pmpaddr_n].
(* The two PMP registers are the only ones of these types. *)
Definition of_pmp (w : update) : bool :=
  match projT1 w with R_vector_64_bitvector_8 _ | R_vector_64_bitvector_64 _ => true | _ => false end.
Lemma masked_kept s t a target : Masked s a -> frame s t (bookkept ++ touched) ->
  register_lookup PC t = Z_to_bv 64 target -> Masked t target.
Proof.
  intros S F P. unmask S. constructor; [exact P | ..].
  all: rewrite F; [assumption | cbn; intros I; repeat destruct I as [I | I]; discriminate I || exact I].
Qed.
Lemma updated_alike ws s u changed : frame s u changed -> frame (updated ws s) (updated ws u) changed.
Proof.
  revert s u. induction ws as [| [r v] ws IH]; intros s u F; [exact F |]. apply IH. intros q Q. cbn [projT1 projT2].
  destruct (register_beq q r) eqn:B; [| rewrite !irrelevant_register_set by exact B; exact (F q Q)].
  assert (q = r) as -> by (destruct q, r; cbn [register_beq] in B; try discriminate;
    autorewrite with register_beq_iffs in B; subst; reflexivity).
  rewrite !register_lookup_set. reflexivity.
Qed.
(* One call, for any one instruction that retires, writes only registers in touched and makes no access to memory. This
   is a premise, for every state that differs from s only in the registers of bookkept, always with the same writes. *)
Theorem masked_call mem s a w inst index own target c :
  Masked s a -> InRam a -> Encodes w inst -> read_le32 mem a = w -> may_fetch s a -> clocked c ->
  (forall r, In r (map (@projT1 _ _) own) -> In r touched) ->
  (forall u, frame s u bookkept -> register_lookup PC u = Z_to_bv 64 a ->
    register_lookup nextPC u = Z_to_bv 64 (a + 4) ->
    exists n, Serves mem u (execute inst) (Retire_Success tt) own [] n) ->
  register_lookup nextPC (updated (put_reg nextPC (Z_to_bv 64 (a + 4)) :: own) s) = Z_to_bv 64 target ->
  exists ws n, let t := updated ws (updated c s) in
    Serves mem (updated c s) (try_step index false) false ws [bus_event a (Z_to_bv 32 w)] n /\
    filter of_pmp ws = filter of_pmp own /\ frame (updated own s) t bookkept /\ Masked t target /\
    (only_timer s -> only_timer t).
Proof.
  intros S R E L G C O Ex N. set (u := updated c s).
  assert (forall r, r <> R_bitvector_64 mcycle -> r <> R_bitvector_64 mtime ->
    register_lookup r u = register_lookup r s) as U
    by (intros r A B; apply updated_elsewhere; intros I; destruct (C r I); contradiction).
  destruct (samples_timer mem u) as (v & n1 & T & Q).
  destruct (counts_or_not (updated [put_reg mip v] u)) as [b B]. destruct (result_serves mem _ _ _ B) as [n2 I].
  set (o := updated [put_reg mip v; put_reg minstret_increment b] u).
  assert (Masked o a) as S' by (unmask S; constructor; unfold o; cbn [updated List.fold_left projT1 projT2 put_reg];
    rewrite !irrelevant_register_set by reflexivity; rewrite U by discriminate; assumption).
  set (few := [R_bitvector_64 mip; R_bool minstret_increment; R_bitvector_64 mcycle; R_bitvector_64 mtime]).
  assert (frame s o few) as F.
  { intros r K. unfold o. cbn [updated List.fold_left projT1 projT2 put_reg]. cbn [few In] in K.
    rewrite <- U by (intros ->; apply K; tauto).
    apply (updated_elsewhere [put_reg mip v; put_reg minstret_increment b] u). cbn. tauto. }
  assert (forall r, In r few -> In r bookkept) as W by (cbn; tauto).
  assert (may_fetch o a) as G' by (apply (fetch_same s); [apply F; cbn; intuition discriminate .. | exact G]).
  set (step := put_reg nextPC (Z_to_bv 64 (a + 4))) in *.
  destruct (Ex (updated [step] o)) as [n3 X].
  { intros r K. rewrite updated_elsewhere by (cbn; intros [<- | []]; apply K; cbn; tauto). apply F. intros J.
    exact (K (W r J)). }
  { rewrite updated_elsewhere by (cbn; intuition discriminate). exact (masked_pc _ _ S'). }
  { apply register_lookup_set. }
  destruct (masked_acts mem o a w inst index own [] n3 S' R E L G' X) as [n4 Y].
  set (z := updated own (updated [step] o)).
  assert (frame (updated (step :: own) s) z few) as Fz by exact (updated_alike (step :: own) s o few F).
  assert (forall r, ~ In r touched -> register_lookup r z = register_lookup r (updated [step] o)) as K
    by (intros r J; apply updated_elsewhere; intros I'; exact (J (O r I'))).
  assert (register_lookup nextPC z = Z_to_bv 64 target) as N' by (rewrite <- N; apply Fz; cbn; intuition discriminate).
  assert (register_lookup minstret_increment z = b) as B'.
  { rewrite K by (cbn; intuition discriminate). unfold o. cbn [updated List.fold_left projT1 projT2 step put_reg].
    rewrite irrelevant_register_set by reflexivity. apply register_lookup_set. }
  destruct (after_retiring mem z inst w) as [n5 V].
  { rewrite K by (cbn; intuition discriminate). rewrite updated_elsewhere by (cbn; intuition discriminate).
    exact (masked_active _ _ S'). }
  { rewrite K by (cbn; intuition discriminate). rewrite updated_elsewhere by (cbn; intuition discriminate).
    exact (masked_trigger _ _ S'). }
  rewrite N', B' in V. set (last := put_reg PC (Z_to_bv 64 target) :: counts_if b z ++
    [put_reg written_event_index None]) in *.
  exists (put_reg mip v :: put_reg minstret_increment b :: (step :: own) ++ last),
    (n1 + (1 + (n2 + (1 + (1 + (n4 + n5))))))%nat.
  assert (updated (put_reg mip v :: put_reg minstret_increment b :: (step :: own) ++ last) u = updated last z) as Final
    by (change (updated (put_reg mip v :: put_reg minstret_increment b :: (step :: own) ++ last) u) with
      (updated ((step :: own) ++ last) o); rewrite updated_app; reflexivity).
  assert (forall r, ~ In r [R_bitvector_64 PC; R_bitvector_64 minstret;
    R_k03_pair_written_event_index written_event_index] ->
    register_lookup r (updated last z) = register_lookup r z) as Last.
  { intros r J. apply updated_elsewhere. unfold last, counts_if. intros J'. apply J.
    destruct b; cbn in J'; repeat destruct J' as [<- | J']; try contradiction; cbn; tauto. }
  assert (frame (updated own s) (updated last z) bookkept) as Ff.
  { intros r J. rewrite Last by (intros J'; apply J; revert J'; cbn; tauto).
    rewrite Fz by (intros J'; exact (J (W r J'))).
    apply (updated_alike own s (updated [step] s) [R_bitvector_64 nextPC]).
    - intros q Q'. apply updated_elsewhere. cbn. intros [<- | []]. apply Q'. left. reflexivity.
    - intros [<- | []]. apply J. cbn. tauto. }
  assert (frame s (updated last z) (bookkept ++ touched)) as Fs.
  { intros r J. rewrite Ff by (intros J'; apply J, in_or_app; left; exact J'). apply updated_elsewhere. intros J'.
    apply J, in_or_app. right. exact (O r J'). }
  cbv zeta. rewrite Final. split; [| split; [| split; [exact Ff | split]]].
  - assert (register_lookup cur_privilege u = Machine /\ register_lookup hart_state u = HART_ACTIVE tt) as [Um Uh]
      by (split; rewrite U by discriminate; apply S).
    eapply serves_as; [unfold try_step, Defs.bind0; within T; reads_any; within I; eapply serves_write; [reflexivity |];
      reads_any;
      lazymatch goal with |- @Serves ?A ?m ?s _ ?x ?w ?b ?n =>
        change (@Serves A m s (Defs.bind (run_hart_active index) after_active) x w b n) end;
      exact (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ Y V) | reflexivity .. | lia].
  - cbn [filter of_pmp projT1 put_reg List.app step]. rewrite filter_app. unfold last, counts_if. destruct b; cbn;
      apply app_nil_r.
  - apply (masked_kept s _ a); [exact S | exact Fs |]. unfold last. cbn [updated List.fold_left projT1 projT2 put_reg].
    destruct b; unfold counts_if; cbn [updated List.fold_left projT1 projT2 put_reg List.app];
      rewrite !irrelevant_register_set by reflexivity; apply register_lookup_set.
  - intros [M P]. split; [rewrite Fs by (cbn; intuition discriminate); exact M |].
    destruct Q as [p ->]; [split; [| destruct P as [p P]; exists p]; rewrite U by discriminate; assumption |]. exists p.
    rewrite Last, K by (cbn; intuition discriminate). unfold o. cbn [updated List.fold_left projT1 projT2 put_reg step].
    rewrite !irrelevant_register_set by reflexivity. apply register_lookup_set.
Qed.

Print Assumptions result_serves.
Print Assumptions fetch_same.
Print Assumptions result_step.
Print Assumptions nothing_taken.
Print Assumptions masked_fetch.
Print Assumptions masked_acts.
Print Assumptions samples_timer.
Print Assumptions counts_or_not.
Print Assumptions after_retiring.
Print Assumptions masked_kept.
Print Assumptions updated_alike.
Print Assumptions masked_call.
