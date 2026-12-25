(* The driver appends this file to Step.v through witness_retired.
   A marker reads a register chosen by an arbitrary function of the
   entire callback payload. No reply influences the continuation. *)
From K03 Require Import Lifted.
Local Open Scope list_scope.
Section Callback.
Variable tag : Call -> register_bitvector_64.
Definition mark (e : option Call) : M unit :=
  match e with
  | Some c => Defs.bind (Defs.read_reg (R_bitvector_64 (tag c))) (fun _ => Ret tt)
  | None => Ret tt
  end.
Definition seen s c := at_reg s (R_bitvector_64 (tag c)).
Definition sample_call := CsrOut (Z_to_bv 12 0x344) (pending_word true).
Definition memory_call := ReadOut Machine (InstructionFetch tt) base_pc 4 linked_word.
Definition fetch_call := @FetchOut 32 base_pc linked_word.
Definition reg_call := IntegerOut (Regidx linked_rd) value.
Definition pc_call := PcOut successor_pc.
Definition retire_call := RetireOut tt.

Lemma record_called {A} mem s a b
   (k : type_of_register (R_bitvector_64 (tag a)) -> M A) x t es :
  a = b ->
  run mem s (k (register_lookup (R_bitvector_64 (tag a)) s)) = Some (x,t,es) ->
  run mem s (Next (RegRead (R_bitvector_64 (tag a)) None) k) = Some (x,t,seen s b :: es).
Proof. intros <- H. eapply take_read. reflexivity. exact H. Qed.
Local Ltac called := eapply record_called;
  [repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal] | ].

Definition sample_log s p := sample_trace s p ++ if p then [] else [seen (rsample s) sample_call].
Lemma sampled_log mem s p (H : Start mem s p) :
 run mem s (Lift.update_mip mark tt) = Some (tt, rsample s, sample_log s p).
Proof.
  destruct H. unfold sample_log, sample_trace. cbn [List.app].
  do 5 take.
  rewrite timer_due.
  destruct s, p; eapply take_write; [apply bv_eq; reflexivity | | apply bv_eq; reflexivity | ].
  - reflexivity.
  - cbn [List.app]. do 3 take. called. reflexivity.
Qed.

Definition active_log s := prefetch_trace ++ fetch_trace s ++
 [seen s memory_call; rd_ev PC base_pc; seen s fetch_call;
  rd_ev cur_privilege Machine; rd_ev PC base_pc; rd_ev cur_privilege Machine;
  rd_ev elp (Z_to_bv 1 0); rd_ev PC base_pc; wr_ev nextPC successor_pc; wr_ev target value;
  seen (did_execute s) reg_call].
Lemma active_logged mem s p (H : Start mem s p) :
 run mem s (Lift.run_hart_active mark 0) = Some (successful, did_execute s, active_log s).
Proof.
  pose proof (loaded_word _ _ _ H) as W. pose proof (start_cfg _ _ _ H) as C.
  destruct H. unfold active_log, prefetch_trace, fetch_trace,
    translate_trace, memory_trace, pmp_trace, bus_trace.
  cbn [List.app List.concat List.repeat].
  do 21 take.
  read_at_base C W.
  called.
  take.
  called.
  do 3 take.
  match goal with |- context [ext_decode ?w] =>
    replace w with linked_word by (apply bv_eq; reflexivity)
  end.
  rewrite decoded.
  do 2 take.
  eapply take_write. apply bv_eq. reflexivity.
  eapply take_write. apply bv_eq. reflexivity.
  called. reflexivity.
Qed.

Definition retire_log s :=
 [rd_ev hart_state (HART_ACTIVE tt); rd_ev hart_state (HART_ACTIVE tt);
  rd_ev nextPC successor_pc; wr_ev PC successor_pc; rd_ev PC successor_pc;
  seen (register_set PC successor_pc (did_execute (ready s))) pc_call;
  rd_ev minstret_increment true; at_reg s minstret;
  wr_ev minstret (successor (register_lookup minstret s));
  wr_ev written_event_index None; rd_ev written_trigger_index None;
  seen (final s) retire_call].
Definition full_log s p := sample_log s p ++ count_trace s ++ active_log (ready s) ++ retire_log s.

Theorem full_logged mem s p (H : Start mem s p) :
 run mem s (Lift.try_step mark 0 false) = Some (false, final s, full_log s p).
Proof.
  pose proof (active_logged _ _ _ (ready_start _ _ _ H)) as A.
  unfold Lift.try_step, full_log, count_trace, retire_log.
  cbv beta iota zeta delta [Defs.bind0].
  refine (combine_pair (sampled_log _ _ _ H) _ _ _ _ _ _).
  pose proof (start_filter _ _ _ H) as F. destruct H.
  cbn [List.app].
  destruct s.
  do 3 take.
  eapply take_write.
  { cbn [counter_priv_filter_bit]. rewrite F. reflexivity. }
  take.
  refine (combine A _ _ _ _ _).
  do 3 take.
  eapply take_write. reflexivity.
  take. called. do 2 take.
  eapply take_write. apply bv_eq. reflexivity.
  eapply take_write. reflexivity.
  take. called. reflexivity.
Qed.

Theorem correspondence mem s p (H : Start mem s p) :
 Lift.try_step silent = rv64d.try_step /\
 run mem s (rv64d.try_step 0 false) = Some (false, final s, step_trace s p) /\
 run mem s (Lift.try_step mark 0 false) = Some (false, final s, full_log s p).
Proof.
  split. exact erase_try_step. split. exact (step_execution _ _ _ H). exact (full_logged _ _ _ H).
Qed.
End Callback.

Lemma event_counts tag s p :
  List.length (step_trace s p) = (if p then 133 else 135)%nat /\
  List.length (full_log tag s p) = (if p then 138 else 141)%nat.
Proof. destruct p; split; reflexivity. Qed.

(* Specialise the arbitrary tags to two register reads absent from the
   original trace. For every Boolean observation of a payload, recover the
   ordered observations and, by dropping markers, every original event. *)
Definition predicted p :=
  (if p : bool then [] else [sample_call]) ++
  [memory_call; fetch_call; reg_call; pc_call; retire_call].
Definition bit_tag (f : Call -> bool) c := if f c then x31 else x30.
Definition label (e : event) : option bool :=
  match e with
  | IEvent (RegRead (R_bitvector_64 x30) None) _ => Some false
  | IEvent (RegRead (R_bitvector_64 x31) None) _ => Some true
  | _ => None
  end.
Definition bits (es : list event) : list bool :=
  List.flat_map (fun e => match label e with Some b => [b] | None => [] end) es.
Definition drop (es : list event) : list event :=
  List.filter (fun e => match label e with Some _ => false | None => true end) es.

Lemma project s p f :
  let es := full_log (bit_tag f) s p in
  bits es = List.map f (predicted p) /\ drop es = step_trace s p.
Proof.
  cbv zeta. unfold full_log, sample_log, active_log, retire_log, seen, bit_tag, predicted.
  destruct p; cbn [List.app List.map];
  repeat match goal with |- context [if f ?c then x31 else x30] => destruct (f c) end;
  split; reflexivity.
Qed.

Theorem exact_sites mem s p (H : Start mem s p) :
  Lift.try_step silent = rv64d.try_step /\
  run mem s (rv64d.try_step 0 false) = Some (false, final s, step_trace s p) /\
  forall f : Call -> bool, exists es,
  run mem s (Lift.try_step (mark (bit_tag f)) 0 false) = Some (false, final s, es) /\
  drop es = step_trace s p /\ bits es = List.map f (predicted p).
Proof.
  split. exact erase_try_step. split. exact (step_execution _ _ _ H).
  intro f. exists (full_log (bit_tag f) s p).
  split. apply full_logged. exact H. split. exact (proj2 (project s p f)). exact (proj1 (project s p f)).
Qed.

Check exact_sites.
Print Assumptions record_called.
Print Assumptions sampled_log.
Print Assumptions active_logged.
Print Assumptions full_logged.
Print Assumptions correspondence.
Print Assumptions event_counts.
Print Assumptions project.
Print Assumptions exact_sites.
