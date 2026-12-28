(* K0.10. One arrival at every boundary of the 22 calls, at every allowed base. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
From K09 Require Import Loads Access Fault Program.
From K10 Require Import Clock Handler Track Pace.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* K0.7's start state with the protection that K0.9 leaves, the timer enabled
   and its deadline d one tick away. *)
Definition start_armed b v p d := updated [put_reg pmpcfg_n (configs 0x1c); put_reg mie timer_only;
  put_reg mtimecmp (Z_to_bv 64 d); put_reg mtime (Z_to_bv 64 (d - 1))] (start b v p).
Definition first_view p := {| spot := 0; low := false;
  holds := fun sl => match sl with InEpc => Place 4096 | _ => Held (slot_reg sl) end;
  moved := false; ticked := false; pends := p; retirements := 0 |}.
Lemma armed_start b v p d : 1 <= d < final_deadline ->
  Ground b d (start_armed b v p d) /\ Tracked b d (first_view p) (start_armed b v p d) (start_armed b v p d).
Proof.
  intro D. split.
  - constructor; [constructor | | | split | | | lia]; reflexivity.
  - constructor; [rewrite Z.add_0_r | | | intros [] | | | | | |]; try reflexivity.
    + cbn [first_view retirements]. unfold count. rewrite Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity.
    + intros r _. reflexivity.
Qed.

(* The generated CSR writes accept the three preset fields as they are. *)
Lemma armed_legal b v p d : Allowed b -> let s := start_armed b v p d in
  legalize_mie (Z_to_bv 64 0) (register_lookup mie s) = Ret (register_lookup mie s) /\
  legalize_tvec (Z_to_bv 64 0) (register_lookup mtvec s) plat_mtvec_direct_mode_supported
    plat_mtvec_direct_base_alignment_exp plat_mtvec_vectored_mode_supported
    plat_mtvec_vectored_base_alignment_exp = Ret (register_lookup mtvec s) /\
  legalize_xepc (register_lookup mepc s) = Ret (register_lookup mepc s).
Proof.
  intros A s. destruct (start_legal b v p A) as (V & E & _). split; [|split; [exact V | exact E]].
  change (register_lookup mie s) with timer_only. vm_compute. f_equal. apply bv_eq. reflexivity.
Qed.

(* Arrival k: the tick falls directly before call k of the 22. *)
Definition arrival (k : nat) := plat_insns_per_tick - Z.of_nat k.
Definition run_of case k p := follow case (arrival k) (first_view p) 22.
Notation armed_after b v p d case k i := (updated (paced_writes (arrival k) (start_armed b v p d)
  (turns_for b (start_armed b v p d) (firstn i (run_of case k p)))) (start_armed b v p d)).

(* The traps in a list of writes, each with the deadline that it finds. A trap
   writes mcause twice, first with the interrupt bit and then with the code. *)
Fixpoint traps_in (deadline : bv 64) (ws : list update) : list (bv 64 * bv 64) :=
  match ws with
  | existT (R_bitvector_64 mtimecmp) x :: rest => traps_in x rest
  | existT (R_bitvector_64 mcause) _ :: existT (R_bitvector_64 mcause) x :: rest =>
      (x, deadline) :: traps_in deadline rest
  | _ :: rest => traps_in deadline rest
  | [] => []
  end.
Definition expected_traps case (k : nat) : list (Z * bool) :=
  match case with
  | NormalCase => if (k <=? 2)%nat then [(timer_cause, false); (8, true)] else [(8, false); (timer_cause, false)]
  | DropCase => if (k <=? 2)%nat then [(timer_cause, false); (8, true); (8, true)] else
      if (k <=? 13)%nat then [(8, false); (timer_cause, false); (8, true)] else [(8, false); (8, false)]
  | EarlyCase => if (k <=? 2)%nat then [(timer_cause, false); (8, true)] else [(8, false)]
  end.
Definition expected_writes case (k : nat) : nat := match case with
  | NormalCase => 196
  | DropCase => if (k <=? 13)%nat then 206 else 188
  | EarlyCase => if (k <=? 2)%nat then 190 else 179
  end.
Definition expected_effects case (k : nat) (p : bool) : nat :=
  let quiet_start : nat := match case with
  | NormalCase => 3021
  | DropCase => if (k <=? 13)%nat then 3046 else 2929
  | EarlyCase => if (k <=? 2)%nat then 3248 else if (k <=? 12)%nat then 2616 else 2612
  end%nat in
  (if p then if k =? 0 then quiet_start - 2 else quiet_start + 2 else quiet_start)%nat.
Lemma paced_length ts : forall c s, List.length (paced_writes c s ts) =
  ((fix go c ts := match ts with [] => 0 | t :: rest =>
    (if tick_due c then 2 else 0) + List.length (turn_writes t) + go (next_count c) rest end) c ts)%nat.
Proof.
  induction ts as [|t rest IH]; intros c s; [reflexivity |]. cbn [paced_writes]. rewrite !List.length_app, IH.
  unfold clock_writes. destruct (tick_due c); cbn [List.length]; lia.
Qed.
Lemma run_counts b s0 case k p : (k <= 14)%nat -> let l := run_of case k p in
  List.length l = 22%nat /\ paced_count (arrival k) (turns_for b s0 l) = expected_effects case k p /\
  List.length (paced_writes (arrival k) s0 (turns_for b s0 l)) = expected_writes case k.
Proof.
  intros K l. rewrite paced_length. subst l.
  do 15 (destruct k as [|k]; [destruct case, p; repeat split; vm_compute; reflexivity |]). lia.
Qed.
Definition found d (x : Z * bool) := (Z_to_bv 64 (fst x), Z_to_bv 64 (if snd x then final_deadline else d)).
Lemma run_traps b d s0 case k p : (k <= 14)%nat ->
  traps_in (Z_to_bv 64 d) (paced_writes (arrival k) s0 (turns_for b s0 (run_of case k p))) =
  map (found d) (expected_traps case k).
Proof.
  intros K. do 15 (destruct k as [|k]; [destruct case, p; lazy -[Z_to_bv]; reflexivity |]). lia.
Qed.

(* Every bus operation is a fetch. *)
Definition event_word e := match e with Retires d => deed_word d | Asks => 0x00000073 | TimerTaken => 0 end.
Definition bus_fetches b (l : list (View * Event)) : list k05_event := List.flat_map (fun x => match snd x with
  | TimerTaken => [] | e => [bus_event (b + spot (fst x)) (Z_to_bv 32 (event_word e))] end) l.
Lemma only_fetches b s0 l : List.concat (map turn_buses (turns_for b s0 l)) = bus_fetches b l.
Proof.
  unfold turns_for, bus_fetches. induction l as [|[w e] l IH]; [reflexivity |].
  cbn [map List.concat List.flat_map fst snd]. rewrite IH. destruct e; reflexivity.
Qed.
Lemma answers ts : map (fun _ : Turn => false) ts = List.repeat false (List.length ts).
Proof. induction ts as [|t ts IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

(* The 22 calls and the tick, for each case and arrival. *)
Record TimerRun case b d mem v p k : Prop := {
  run_calls : Paces mem (arrival k) 0 (start_armed b v p d) (turns_for b (start_armed b v p d) (run_of case k p));
  run_states : forall i, Tracked b d (left_by (first_view p) (firstn i (run_of case k p)))
    (start_armed b v p d) (armed_after b v p d case k i);
  run_whole :
    let ws := paced_writes (arrival k) (start_armed b v p d) (turns_for b (start_armed b v p d) (run_of case k p)) in
    Completes mem (start_armed b v p d) (paced (arrival k) 0 22) (List.repeat false 22)
      (armed_after b v p d case k 22) ws (bus_fetches b (run_of case k p)) (expected_effects case k p) /\
    List.length ws = expected_writes case k /\ traps_in (Z_to_bv 64 d) ws = map (found d) (expected_traps case k)
}.
Theorem timer_runs case b d mem v p k :
  Allowed b -> TimerWords b case mem -> 1 <= d < final_deadline -> (k <= 14)%nat -> TimerRun case b d mem v p k.
Proof.
  intros A L D K. destruct (armed_start b v p d D) as [G T].
  destruct (follows b case d mem _ A L G 22 (arrival k) 0 (first_view p) _ T) as [R B]; [discriminate | lia |].
  fold (run_of case k p) in R, B.
  destruct (run_counts b (start_armed b v p d) case k p K) as (N & E & W).
  constructor; [exact R | exact B |]. intro ws.
  pose proof (serves_completes _ _ _ _ _ _ _ (paces_serve _ _ _ _ _ R)) as F.
  unfold turns_for in F at 1 2. rewrite answers, !List.length_map, N, E, only_fetches in F.
  split; [|split; [exact W | exact (run_traps b d _ case k p K)]].
  rewrite List.firstn_all2 by (rewrite N; lia). exact F.
Qed.

(* The round trip without the interrupt and what the interrupt adds. *)
Definition undisturbed := [(0, 0x30200073); (4096, 0x02a00293); (4100, 0x00000073); (4, 0x340292f3); (8, 0x342022f3);
  (12, 0x0002cc63); (16, 0x341022f3); (20, 0x00428293); (24, 0x34129073); (28, 0x12300513); (32, 0x00c0006f);
  (44, 0x340022f3); (48, 0x30200073); (4104, 0x00000597); (4108, 0x0000006f)].
Definition handling r := [(r, 0); (4, 0x340292f3); (8, 0x342022f3); (12, 0x0002cc63); (36, 0x020042b7);
  (40, 0x0052b023); (44, 0x340022f3); (48, 0x30200073)].
Definition taken_at (k : nat) : nat := if (k =? 0)%nat then 1 else if (3 <=? k)%nat && (k <=? 12)%nat then 13 else k.
Definition told (x : View * Event) := (spot (fst x), event_word (snd x)).
Lemma eight_more k p : (k <= 14)%nat -> let j := taken_at k in map told (run_of NormalCase k p) =
  firstn 22 (firstn j undisturbed ++ handling (fst (nth j undisturbed (0, 0))) ++ skipn j undisturbed).
Proof. intros K. do 15 (destruct k as [|k]; [destruct p; vm_compute; reflexivity |]). lia. Qed.
Lemma normal_flags k p i : (k <= 14)%nat -> (i <= 22)%nat -> let j := taken_at k in
  let w := left_by (first_view p) (firstn i (run_of NormalCase k p)) in
  moved w = (j + 6 <=? i)%nat /\ ticked w = (k <? i)%nat /\
  (pends w = if (i =? 0)%nat then p else (k <? i)%nat && (i <=? j + 6)%nat) /\
  (k <= i <= j -> low w = (i =? j))%nat.
Proof.
  intros K I. do 15 (destruct k as [|k]; [do 23 (destruct i as [|i];
    [destruct p; vm_compute; repeat split; intros [? ?]; first [reflexivity | lia] |]); lia |]). lia.
Qed.

Definition integers := [x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13; x14; x15; x16; x17; x18; x19; x20; x21;
  x22; x23; x24; x25; x26; x27; x28; x29; x30; x31].
(* What the interrupted code could notice. *)
Definition noticeable := map R_bitvector_64 integers ++ [R_bitvector_64 PC; R_Privilege cur_privilege;
  R_bitvector_64 mstatus; R_bitvector_64 mie; R_vector_64_bitvector_8 pmpcfg_n; R_vector_64_bitvector_64 pmpaddr_n].
Lemma same_view b d w z s0 s t : Tracked b d w s0 s -> Tracked b d z s0 t ->
  spot w = spot z -> low w = low z -> (forall sl, In sl [InX5; InX10; InX11] -> holds w sl = holds z sl) ->
  forall r, In r noticeable -> register_lookup r t = register_lookup r s.
Proof.
  intros T U P L H r I.
  assert (forall sl, In sl [InX5; InX10; InX11] -> register_lookup (R_bitvector_64 (slot_reg sl)) t =
    register_lookup (R_bitvector_64 (slot_reg sl)) s) as V.
  { intros sl J. rewrite (tracked_values _ _ _ _ _ U), (tracked_values _ _ _ _ _ T), (H sl J). reflexivity. }
  pose proof (V InX5 ltac:(cbn; tauto)) as V5. pose proof (V InX10 ltac:(cbn; tauto)) as V10.
  pose proof (V InX11 ltac:(cbn; tauto)) as V11. cbn [slot_reg] in V5, V10, V11.
  assert (register_lookup PC t = register_lookup PC s /\
    register_lookup cur_privilege t = register_lookup cur_privilege s /\
    register_lookup mstatus t = register_lookup mstatus s) as (Pc & Mode & St).
  { rewrite (tracked_pc _ _ _ _ _ U), (tracked_pc _ _ _ _ _ T), (tracked_mode _ _ _ _ _ U), (tracked_mode _ _ _ _ _ T),
      (tracked_status _ _ _ _ _ U), (tracked_status _ _ _ _ _ T), P, L. repeat split. }
  cbn in I. repeat destruct I as [<- | I]; try contradiction; try assumption;
    (etransitivity; [apply (tracked_rest _ _ _ _ _ U) | symmetry; apply (tracked_rest _ _ _ _ _ T)]; unlisted).
Qed.
Lemma kept_integers b d w s0 s : Tracked b d w s0 s -> forall r, In r integers -> ~ In r [x5; x10; x11] ->
  register_lookup (R_bitvector_64 r) s = register_lookup (R_bitvector_64 r) s0.
Proof.
  intros T r I O. apply (tracked_rest _ _ _ _ _ T). clear - I O. intro J.
  cbn [timer_changes In] in J. repeat destruct J as [J | J]; try discriminate J; try contradiction J;
    injection J as <-; first [apply O; cbn; tauto | exfalso; revert I; unlisted].
Qed.

(* K0.10's main result: one call, one expiry, no trace of the interrupt and a
   bounded acknowledgement. S i is the state after i calls and j the call that
   takes the interrupt. Runs.v and Once.v apply it to the two linked files. *)
Definition OneInterrupt b d v p k : Prop :=
  let j := taken_at k in
  map told (run_of NormalCase k p) =
    firstn 22 (firstn j undisturbed ++ handling (fst (nth j undisturbed (0, 0))) ++ skipn j undisturbed) /\
  (forall i, (i <= 22)%nat -> let s := armed_after b v p d NormalCase k i in
    register_lookup mtimecmp s = Z_to_bv 64 (if (j + 6 <=? i)%nat then final_deadline else d) /\
    register_lookup mtime s = Z_to_bv 64 (if (k <? i)%nat then d else d - 1) /\
    register_lookup mip s = pending_word (if (i =? 0)%nat then p else (k <? i)%nat && (i <=? j + 6)%nat)) /\
  (forall i, (k <= i <= j)%nat ->
    register_lookup cur_privilege (armed_after b v p d NormalCase k i) = if (i =? j)%nat then User else Machine) /\
  (forall r, In r noticeable -> register_lookup r (armed_after b v p d NormalCase k (j + 8)) =
    register_lookup r (armed_after b v p d NormalCase k j)) /\
  (let s := start_armed b v p d in let t := armed_after b v p d NormalCase k 22 in
    register_lookup PC t = Z_to_bv 64 (b + 4108) /\ register_lookup cur_privilege t = User /\
    register_lookup x5 t = Z_to_bv 64 42 /\ register_lookup x10 t = Z_to_bv 64 291 /\
    register_lookup x11 t = Z_to_bv 64 (b + 4104) /\
    register_lookup minstret t = count (register_lookup minstret s) 20 /\
    forall r, In r integers -> ~ In r [x5; x10; x11] ->
      register_lookup (R_bitvector_64 r) t = register_lookup (R_bitvector_64 r) s) /\
  (k <= j /\ j + 6 - k <= 16 /\ j + 8 - k <= 18)%nat.
Theorem one_interrupt b d mem v p k :
  Allowed b -> TimerWords b NormalCase mem -> 1 <= d < final_deadline -> (k <= 14)%nat -> OneInterrupt b d v p k.
Proof.
  intros A L D K. cbv beta delta [OneInterrupt]. intro j.
  destruct (timer_runs NormalCase b d mem v p k A L D K) as [_ B _].
  split; [exact (eight_more k p K) |]. split; [|split; [|split; [|split]]].
  - intros i I s. destruct (normal_flags k p i K I) as (M & C & P & _). pose proof (B i) as T. unfold s.
    rewrite (tracked_deadline _ _ _ _ _ T), (tracked_time _ _ _ _ _ T), (tracked_pending _ _ _ _ _ T), M, C, P. auto.
  - intros i I. assert (i <= 22)%nat as I' by (subst j; unfold taken_at in I;
      destruct (Nat.eqb_spec k 0), (Nat.leb_spec 3 k), (Nat.leb_spec k 12); cbn [andb] in I; lia).
    destruct (normal_flags k p i K I') as (_ & _ & _ & Lo). rewrite (tracked_mode _ _ _ _ _ (B i)), (Lo I).
    fold j. destruct (i =? j)%nat; reflexivity.
  - pose proof (B j) as T. pose proof (B (j + 8)%nat) as U. subst j. clear A L D B. intros r I.
    refine (same_view _ _ _ _ _ _ _ T U _ _ _ r I); clear T U I;
      do 15 (destruct k as [|k]; [try intros sl J; destruct p;
        try (cbn [In] in J; repeat destruct J as [<- | J]; [..| contradiction]); vm_compute; reflexivity |]); lia.
  - pose proof (B 22%nat) as T.
    assert (let w := left_by (first_view p) (firstn 22 (run_of NormalCase k p)) in
      (spot w, low w, holds w InX5, holds w InX10, holds w InX11, retirements w) =
      (4108, true, Const 42, Const 291, Place 4104, 20)) as E.
    { clear - K. do 15 (destruct k as [|k]; [destruct p; vm_compute; reflexivity |]). lia. }
    cbv zeta in E. injection E as E1 E2 E3 E4 E5 E6. pose proof (tracked_values _ _ _ _ _ T) as V.
    pose proof (V InX5) as V5. pose proof (V InX10) as V10. pose proof (V InX11) as V11.
    cbn [slot_reg] in V5, V10, V11.
    rewrite E3 in V5. rewrite E4 in V10. rewrite E5 in V11.
    pose proof (tracked_pc _ _ _ _ _ T) as Pc. rewrite E1 in Pc. pose proof (tracked_mode _ _ _ _ _ T) as Mode.
    rewrite E2 in Mode.
    pose proof (tracked_count _ _ _ _ _ T) as N. rewrite E6 in N.
    split; [exact Pc |]. split; [exact Mode |]. split; [exact V5 |]. split; [exact V10 |]. split; [exact V11 |].
    split; [exact N |]. exact (kept_integers _ _ _ _ _ T).
  - subst j. unfold taken_at. destruct (Nat.eqb_spec k 0), (Nat.leb_spec 3 k), (Nat.leb_spec k 12); cbn [andb]; lia.
Qed.

(* How the two changed programs end. After a dropped saved PC the last arrival
   is late: due and still waiting. After an early store the arrivals from 3 on
   are lost: User runs, nothing is pending and the deadline is gone. *)
Theorem other_ends case b d mem v p k :
  Allowed b -> TimerWords b case mem -> 1 <= d < final_deadline -> (k <= 14)%nat ->
  let t := armed_after b v p d case k 22 in
  match case with
  | NormalCase => True
  | DropCase => if (k <=? 13)%nat then register_lookup mtimecmp t = Z_to_bv 64 final_deadline else
      register_lookup cur_privilege t = Machine /\ register_lookup mip t = Z_to_bv 64 0x80 /\
      register_lookup mtimecmp t = Z_to_bv 64 d /\ register_lookup mtime t = Z_to_bv 64 d
  | EarlyCase => register_lookup mtimecmp t = Z_to_bv 64 final_deadline /\ if (k <=? 2)%nat then True else
      register_lookup PC t = Z_to_bv 64 (b + 4108) /\ register_lookup cur_privilege t = User /\
      register_lookup mip t = Z_to_bv 64 0
  end.
Proof.
  intros A L D K t. pose proof (run_states _ _ _ _ _ _ _ (timer_runs case b d mem v p k A L D K) 22) as T.
  assert (let w := left_by (first_view p) (firstn 22 (run_of case k p)) in match case with
    | NormalCase => True
    | DropCase => if (k <=? 13)%nat then moved w = true else
        (low w, pends w, moved w, ticked w) = (false, true, false, true)
    | EarlyCase => moved w = true /\ if (k <=? 2)%nat then True else (spot w, low w, pends w) = (4108, true, false)
    end) as E.
  { clear - K. do 15 (destruct k as [|k]; [destruct case, p; vm_compute; auto |]). lia. }
  cbv zeta in E. subst t. pose proof (tracked_deadline _ _ _ _ _ T) as De. pose proof (tracked_time _ _ _ _ _ T) as Ti.
  pose proof (tracked_pending _ _ _ _ _ T) as Pe. pose proof (tracked_mode _ _ _ _ _ T) as Mode.
  pose proof (tracked_pc _ _ _ _ _ T) as Pc. clear T.
  destruct case; [exact Logic.I | |].
  - destruct (k <=? 13)%nat; [rewrite E in De; exact De |]. injection E as E1 E2 E3 E4.
    rewrite E1 in Mode. rewrite E2 in Pe. rewrite E3 in De. rewrite E4 in Ti. auto.
  - destruct E as [E1 E]. rewrite E1 in De. split; [exact De |]. destruct (k <=? 2)%nat; [exact Logic.I |].
    injection E as E2 E3 E4. rewrite E2 in Pc. rewrite E3 in Mode. rewrite E4 in Pe. auto.
Qed.

Check timer_runs.
Check one_interrupt.
Check other_ends.

Print Assumptions armed_start.
Print Assumptions armed_legal.
Print Assumptions paced_length.
Print Assumptions run_counts.
Print Assumptions run_traps.
Print Assumptions only_fetches.
Print Assumptions answers.
Print Assumptions timer_runs.
Print Assumptions eight_more.
Print Assumptions normal_flags.
Print Assumptions same_view.
Print Assumptions kept_integers.
Print Assumptions one_interrupt.
Print Assumptions other_ends.
