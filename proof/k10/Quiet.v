(* K0.10. A timer entry that is taken again although the deadline has moved. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
From K09 Require Import Loads Access Fault Program.
From K10 Require Import Clock Handler Track Pace Timer.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* A timer entry that comes again after the store. The model takes none, so
   start from any state in which User can stand and apply what an entry
   writes. The clock may show any time before the deadline that is in place. *)
Record QuietUser b o s : Prop := {
  quiet_hart : Hart s;
  quiet_pc : register_lookup PC s = Z_to_bv 64 (b + o);
  quiet_mode : register_lookup cur_privilege s = User;
  quiet_status : register_lookup mstatus s = status true false false false;
  quiet_pending : exists p, register_lookup mip s = pending_word p;
  quiet_deadline : register_lookup mtimecmp s = Z_to_bv 64 final_deadline;
  quiet_time : bv_unsigned (register_lookup mtime s) < final_deadline;
  quiet_enables : register_lookup mie s = timer_only;
  quiet_vector : register_lookup mtvec s = Z_to_bv 64 (b + 4);
  quiet_guard : Guarded 0x1c (b / 4 + 1535) s;
  quiet_cycles : register_lookup mcyclecfg s = Z_to_bv 64 0;
  quiet_secure : register_lookup mseccfg s = Z_to_bv 64 0
}.
Definition quiet_view o p := {| spot := o; low := true; holds := fun sl => Held (slot_reg sl); moved := true;
  ticked := false; pends := p; retirements := 0 |}.
Definition next_time s := bv_unsigned (register_lookup mtime s) + 1.
Lemma quiet_tracked b o s : QuietUser b o s -> exists p,
  Ground b (next_time s) s /\ Tracked b (next_time s) (quiet_view o p) s s.
Proof.
  intros [H Pc M S [p P] D T E V G C Q]. exists p. unfold next_time.
  pose proof (bv_unsigned_in_range _ (register_lookup mtime s)) as R.
  split; [constructor; try assumption; lia |].
  constructor; cbn [quiet_view spot low holds moved ticked pends retirements]; try assumption; try reflexivity.
  - replace (bv_unsigned (register_lookup mtime s) + 1 - 1) with (bv_unsigned (register_lookup mtime s)) by lia.
    symmetry. apply Z_to_bv_bv_unsigned.
  - unfold count. rewrite Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity.
  - intros r _. reflexivity.
Qed.
Lemma quiet_again b d s0 w s : Ground b d s0 -> Tracked b d w s0 s -> low w = true -> moved w = true ->
  (ticked w = true -> d < final_deadline) -> QuietUser b (spot w) s.
Proof.
  intros G T L M C. destruct (tracked_ground b d w s0 s G T) as ([H _ _ _] & E & V & U & Y & Q).
  pose proof (ground_deadline _ _ _ G) as D. destruct T as [Pc Mode St _ De Ti _ Pe _ _]. rewrite L in *.
  rewrite M in De. constructor; try assumption; [eexists; exact Pe |].
  destruct (ticked w); [specialize (C eq_refl) |];
    rewrite Ti, word_value by (unfold Word, final_deadline in *; lia); lia.
Qed.
Definition resting := [4096; 4100; 4104; 4108].
(* The interrupted run comes back to such a state. *)
Theorem resumes_quiet b d mem v p k :
  Allowed b -> TimerWords b NormalCase mem -> 1 <= d < final_deadline -> (k <= 14)%nat ->
  exists o, In o resting /\ QuietUser b o (armed_after b v p d NormalCase k (taken_at k + 8)).
Proof.
  intros A L D K.
  pose proof (run_states _ _ _ _ _ _ _ (timer_runs NormalCase b d mem v p k A L D K) (taken_at k + 8)) as T.
  assert (let w := left_by (first_view p) (firstn (taken_at k + 8) (run_of NormalCase k p)) in
    In (spot w) resting /\ low w = true /\ moved w = true) as (R & Lo & M).
  { clear - K. do 15 (destruct k as [|k]; [destruct p; vm_compute; tauto |]). lia. }
  eexists. split; [exact R |]. apply (quiet_again b d _ _ _ (proj1 (armed_start b v p d D)) T Lo M). lia.
Qed.
Definition entry_again b s :=
  sample_writes true ++ timer_saves (register_lookup mcause s) (register_lookup PC s) ++ vectored b.
Theorem repeated_entry b case o s mem index : Allowed b -> TimerWords b case mem -> In o resting -> QuietUser b o s ->
  exists u ws bs n, Completes mem (updated (entry_again b s) s) (calls index 7) (List.repeat false 7) u ws bs n /\
  QuietUser b o u /\ (forall r, In r noticeable -> register_lookup r u = register_lookup r s) /\
  register_lookup minstret u = count (register_lookup minstret s) 7.
Proof.
  intros A L I Q. destruct (quiet_tracked b o s Q) as (p & G & T). set (w := quiet_view o p) in *.
  pose proof (entry_moves b _ w s s T) as E.
  assert (turn_writes (turn_of b s w TimerTaken) = entry_again b s) as W
    by (unfold entry_again; rewrite (quiet_pc _ _ _ Q); reflexivity).
  rewrite W in E.
  destruct (follows b case _ mem s A L G 7 0 index _ _ E) as [R B]; [discriminate | intros _; discriminate |].
  set (l := follow case 0 (after_event w TimerTaken) 7) in *.
  assert (List.length l = 7%nat /\ let z := left_by (after_event w TimerTaken) l in
    (spot z, low z, moved z, ticked z, retirements z) = (o, true, true, false, 7) /\
    forall sl, In sl [InX5; InX10; InX11] -> holds w sl = holds z sl) as (N & Z & V).
  { subst l w. clear - I. cbn [In resting] in I.
    repeat destruct I as [<- | I]; try contradiction; destruct case, p;
      (split; [vm_compute; reflexivity | split; [vm_compute; reflexivity |]]);
      intros sl J; cbn [In] in J; repeat destruct J as [<- | J]; try contradiction; vm_compute; reflexivity. }
  clearbody l. injection Z as Z1 Z2 Z3 Z4 Z5. specialize (B 7%nat). rewrite List.firstn_all2 in B by (rewrite N; lia).
  pose proof (serves_completes _ _ _ _ _ _ _ (paces_serve _ _ _ _ _ R)) as F.
  unfold turns_for in F at 1 2. rewrite answers, !List.length_map, N, paced_calls in F by discriminate.
  do 4 eexists. split; [exact F |].
  split; [rewrite <- Z1; apply (quiet_again b _ s _ _ G B Z2 Z3);
    intro J; discriminate (eq_trans (eq_sym J) Z4) |].
  split; [exact (same_view b _ w _ s s _ T B (eq_sym Z1) (eq_sym Z2) V) |].
  rewrite <- Z5. exact (tracked_count _ _ _ _ _ B).
Qed.

(* From there the program ends as it would have without any entry. *)
Definition remaining o : nat := if o =? 4096 then 13 else if o =? 4100 then 12 else if o =? 4104 then 1 else 0.
Theorem quiet_finish b o s mem index : Allowed b -> TimerWords b NormalCase mem -> In o resting -> QuietUser b o s ->
  exists u ws bs n, Completes mem s (calls index (remaining o)) (List.repeat false (remaining o)) u ws bs n /\
  QuietUser b 4108 u /\
  traps_in (Z_to_bv 64 final_deadline) ws = (if o <=? 4100 then [(Z_to_bv 64 8, Z_to_bv 64 final_deadline)] else []) /\
  register_lookup x5 u = (if o =? 4096 then Z_to_bv 64 42 else register_lookup x5 s) /\
  register_lookup x10 u = (if o <=? 4100 then Z_to_bv 64 291 else register_lookup x10 s) /\
  register_lookup x11 u = (if o <=? 4104 then Z_to_bv 64 (b + 4104) else register_lookup x11 s) /\
  forall r, In r integers -> ~ In r [x5; x10; x11] ->
    register_lookup (R_bitvector_64 r) u = register_lookup (R_bitvector_64 r) s.
Proof.
  intros A L I Q. destruct (quiet_tracked b o s Q) as (p & G & T). set (w := quiet_view o p) in *.
  destruct (follows b NormalCase _ mem s A L G (remaining o) 0 index _ _ T) as [R B]; [discriminate | |].
  { intros _. cbn [In resting] in I. repeat destruct I as [<- | I]; try contradiction; discriminate. }
  set (l := follow NormalCase 0 w (remaining o)) in *.
  assert (List.length l = remaining o /\ traps_in (Z_to_bv 64 final_deadline) (paced_writes 0 s (turns_for b s l)) =
    (if o <=? 4100 then [(Z_to_bv 64 8, Z_to_bv 64 final_deadline)] else []) /\ let z := left_by w l in
    (spot z, low z, moved z, ticked z) = (4108, true, true, false) /\
    holds z InX5 = (if o =? 4096 then Const 42 else Held x5) /\
    holds z InX10 = (if o <=? 4100 then Const 291 else Held x10) /\
    holds z InX11 = (if o <=? 4104 then Place 4104 else Held x11)) as (N & Y & Z & H5 & H10 & H11).
  { subst l w. clear - I. cbn [In resting] in I.
    repeat destruct I as [<- | I]; try contradiction; destruct p;
      (split; [vm_compute; reflexivity | split; [lazy -[Z_to_bv]; reflexivity | vm_compute; auto]]). }
  clearbody l. injection Z as Z1 Z2 Z3 Z4. specialize (B (remaining o)).
  rewrite List.firstn_all2 in B by (rewrite N; lia).
  pose proof (serves_completes _ _ _ _ _ _ _ (paces_serve _ _ _ _ _ R)) as F.
  unfold turns_for in F at 1 2. rewrite answers, !List.length_map, N, paced_calls in F
    by (clear - I; cbn [In resting] in I; repeat destruct I as [<- | I]; try contradiction; discriminate).
  do 4 eexists. split; [exact F |].
  split; [rewrite <- Z1; apply (quiet_again b _ s _ _ G B Z2 Z3);
    intro J; discriminate (eq_trans (eq_sym J) Z4) |].
  split; [exact Y |].
  pose proof (tracked_values _ _ _ _ _ B) as V. pose proof (V InX5) as V5. pose proof (V InX10) as V10.
  pose proof (V InX11) as V11. cbn [slot_reg] in V5, V10, V11.
  rewrite H5 in V5. rewrite H10 in V10. rewrite H11 in V11.
  split; [rewrite V5; destruct (o =? 4096); reflexivity |]. split; [rewrite V10; destruct (o <=? 4100); reflexivity |].
  split; [rewrite V11; destruct (o <=? 4104); reflexivity |]. intros r. exact (kept_integers _ _ _ _ _ B r).
Qed.

Check resumes_quiet.
Check repeated_entry.
Check quiet_finish.

Print Assumptions quiet_tracked.
Print Assumptions quiet_again.
Print Assumptions resumes_quiet.
Print Assumptions repeated_entry.
Print Assumptions quiet_finish.
