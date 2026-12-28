(* K0.10. The theorems on the two linked files, whose words select the case. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Files Steps Round.
From K09 Require Import Loads Access Fault Program Window.
From K10 Require Import TimerFiles Clock Handler Track Pace Timer.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition linked_timers : list (Z * File) :=
  [(timer_first_entry, {| machine_bytes := timer_first_machine; user_bytes := timer_first_user |});
   (timer_second_entry, {| machine_bytes := timer_second_machine; user_bytes := timer_second_user |})].
Definition timer_case f : option TimerCase := List.find (fun case =>
  (word_of f 24 =? return_word case) && (word_of f 32 =? skip_word case)) [NormalCase; DropCase; EarlyCase].
Lemma timer_words b f mem : In (b, f) linked_timers -> Backs b f mem -> exists case,
  timer_case f = Some case /\ Allowed b /\ TimerWords b case mem.
Proof.
  intros I P. cbn [In linked_timers] in I. destruct I as [I | [I | []]]; injection I as <- <-.
  all: eexists; split; [vm_compute; reflexivity |].
  all: split; [unfold Allowed; repeat split; discriminate |].
  all: constructor; match goal with |- read_le32 _ ?a = _ =>
    match a with ?b + ?o => idtac | ?b => rewrite <- (Z.add_0_r b) end end.
  all: rewrite (backed_word _ _ _ _ P); [vm_compute; reflexivity |
    intros i J; cbn [In] in J; repeat destruct J as [<- | J]; [discriminate .. | contradiction]].
Qed.
Theorem linked_timer b f mem : In (b, f) linked_timers -> Backs b f mem -> exists case,
  timer_case f = Some case /\ Allowed b /\ TimerWords b case mem /\
  forall v p d k, 1 <= d < final_deadline -> (k <= 14)%nat ->
    TimerRun case b d mem v p k /\ (case = NormalCase -> OneInterrupt b d v p k).
Proof.
  intros I P. destruct (timer_words b f mem I P) as (case & E & A & L). exists case.
  split; [exact E |]. split; [exact A |]. split; [exact L |]. intros v p d k D K.
  split; [exact (timer_runs case b d mem v p k A L D K) | intros ->; exact (one_interrupt b d mem v p k A L D K)].
Qed.

(* How often each trap is taken, for the arrivals 0 to 14 in turn. The run
   itself gives the numbers. The files give what they have to be. *)
Definition times (cause : Z) (l : list (bv 64 * bv 64)) : nat :=
  List.length (List.filter (fun x => bv_unsigned (fst x) =? cause) l).
Definition file_traps f cause : list nat := match timer_case f with
  | Some case => map (fun k => times cause (map (found 1) (expected_traps case k))) (seq 0 15)
  | None => []
  end.
Theorem linked_traps b f mem v p d k :
  In (b, f) linked_timers -> Backs b f mem -> 1 <= d < final_deadline -> (k <= 14)%nat ->
  exists t es, serve_run mem (start_armed b v p d) (paced (arrival k) 0 22) = Some (List.repeat false 22, t, es) /\
  forall cause, times cause (traps_in (Z_to_bv 64 d) (writes es)) = nth k (file_traps f cause) 0%nat.
Proof.
  intros I P D K. destruct (linked_timer b f mem I P) as (case & E & _ & _ & R).
  destruct (run_whole _ _ _ _ _ _ _ (proj1 (R v p d k D K))) as ((es & F & _ & W & _) & _ & T).
  do 2 eexists. split; [exact F |]. intro cause. rewrite W, T. unfold file_traps. rewrite E.
  rewrite (nth_indep _ 0%nat (times cause (map (found 1) (expected_traps case 0))))
    by (rewrite length_map, length_seq; lia).
  rewrite (map_nth (fun k => times cause (map (found 1) (expected_traps case k)))), seq_nth by lia. cbn [Nat.add].
  unfold times. generalize (expected_traps case k). intro l. clear.
  induction l as [|x l IH]; [reflexivity |]. cbn [map List.filter found fst].
  destruct (bv_unsigned (Z_to_bv 64 (fst x)) =? cause); cbn [List.length]; rewrite IH; reflexivity.
Qed.

(* K0.7's witness words with the deadline 5. *)
Theorem timer_witness b f p k : In (b, f) linked_timers -> (k <= 14)%nat -> exists case,
  LegalSaves trap_words /\ Backs b f (load_ram b f) /\ timer_case f = Some case /\
  TimerRun case b 5 (load_ram b f) trap_words p k.
Proof.
  intros I K. pose proof (proj1 (proj2 (proj2 (backed_layout b f (fun _ => Z_to_bv 8 0))))) as P.
  destruct (linked_timer b f _ I P) as (case & E & _ & _ & R). exists case.
  split; [cbn; tauto |]. split; [exact P |]. split; [exact E |]. apply R; [unfold final_deadline; lia | exact K].
Qed.

(* Diagnostic evaluation on each linked file. Every field comes from running
   the calls and the tick, and none from the views. *)
Definition active_row (r : Step) := match r with
  | Step_Execute (result, info) =>
      [kind_of result; bv_unsigned (instr_info_instbits info); level (instr_info_fetch_privilege info)]
  | Step_Pending_Interrupt (I_M_Timer, Machine) => [3; 0; 0]
  | _ => [4; 0; 0]
  end.
Fixpoint timer_rows mem c s index n : list Z :=
  match n with
  | O => []
  | S m =>
    match serve_run mem s (if tick_due c then tick_clock tt else returnM tt) with
    | None => []
    | Some (_, u, tick) =>
      match serve_run mem u (try_step index false), serve_run mem (opened u) (run_hart_active index) with
      | Some (r, t, es), Some (result, _, _) =>
        let word := fun q => bv_unsigned (register_lookup (R_bitvector_64 q) t) in
        bv_unsigned (register_lookup PC s) :: active_row result ++
        [word PC; level (register_lookup cur_privilege t); word x5; word x10; word x11; word mip; word mtimecmp;
         word mtime; word mstatus; word mscratch; word mepc; word mcause; word mtval; word minstret; word mcycle;
         flag r; Z.of_nat (List.length (writes es)); Z.of_nat (List.length (buses es)); Z.of_nat (List.length es);
         Z.of_nat (List.length tick)] ++ timer_rows mem (next_count c) t (index + 1) m
      | _, _ => []
      end
    end
  end.
Definition timer_summary (runs : list (Z * File * bool)) := List.flat_map (fun '(b, f, p) => map (fun k =>
  b :: bv_unsigned (register_lookup mip (start_armed b trap_words p 5)) :: Z.of_nat k ::
  timer_rows (load_ram b f) (arrival k) (start_armed b trap_words p 5) 0 22) (seq 0 15)) runs.

Set Printing Depth 100000.
Eval vm_compute in timer_summary (List.combine linked_timers [false; true]).
Check linked_timer.
Check linked_traps.
Check timer_witness.

Print Assumptions timer_words.
Print Assumptions linked_timer.
Print Assumptions linked_traps.
Print Assumptions timer_witness.
