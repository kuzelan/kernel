(* The generated graph lists local names from the full pre-erasure source.
   Each row gives its identifier and the unmarked, observed and guarded
   successors. Verify closure, including cycles, before using the trace. *)
Definition inside (id : N) := N.ltb id hook_limit.
Definition row_closed (row : N * list N * list N * list N) :=
  let '(src, plain, _, _) := row in
  if inside src then List.forallb inside plain else true.

Lemma graph_checked :
  inside hook_entry = true /\
  List.forallb row_closed hook_rows = true /\
  List.forallb (fun n => negb (inside n)) hook_names = true.
Proof. vm_compute. repeat split. Qed.

Inductive unmarked : N -> Prop :=
| unmarked_entry : unmarked hook_entry
| unmarked_next (a b : N) (plain recorded guarded : list N) :
    unmarked a -> List.In (a,plain,recorded,guarded) hook_rows ->
    List.In b plain -> unmarked b.

Theorem graph_coverage n : unmarked n -> ~ List.In n hook_names.
Proof.
  destruct graph_checked as [entry [rows hooks]].
  assert (closed : forall i, unmarked i -> inside i = true).
  { intros i U. induction U as [|a b plain recorded guarded P IH H E].
    - exact entry.
    - rewrite List.forallb_forall in rows.
      specialize (rows _ H). cbn [row_closed] in rows. rewrite IH in rows.
      rewrite List.forallb_forall in rows. exact (rows _ E). }
  intros U H. rewrite List.forallb_forall in hooks. specialize (hooks _ H).
  cbn beta in hooks. rewrite (closed _ U) in hooks. discriminate.
Qed.

Corollary no_csr_permission_path : ~ unmarked csr_permission_id.
Proof.
  intro U. apply (graph_coverage _ U). unfold hook_names, csr_permission_id.
  repeat first [left; reflexivity | right].
Qed.

Check graph_checked.
Print Assumptions graph_checked.
Check graph_coverage.
Print Assumptions graph_coverage.
Check no_csr_permission_path.
Print Assumptions no_csr_permission_path.

(* Keep the internal instruction announcement distinct from the original
   callback list. Every barrier can perform any action, including a fault.
   Successful replay does not depend on it because no barrier is reached. *)
Section GuardedExecution.
Variable tag : Call -> register_bitvector_64.
Variable announce : forall n : Z, mword n -> register_bitvector_64.
Variable barrier : M unit.

Definition guard_effect (c : GuardCall) : M unit :=
  match c with
  | GCalled e => mark tag e
  | @GAnnounce n w =>
      Defs.bind (Defs.read_reg (R_bitvector_64 (announce n w))) (fun _ => Ret tt)
  | GBarrier => barrier
  end.

Definition announced s := at_reg s (R_bitvector_64 (announce 32 linked_word)).
Definition guarded_active_log s := prefetch_trace ++ fetch_trace s ++
 [seen tag s memory_call; announced s; rd_ev PC base_pc; seen tag s fetch_call;
  rd_ev cur_privilege Machine; rd_ev PC base_pc; rd_ev cur_privilege Machine;
  rd_ev elp (Z_to_bv 1 0); rd_ev PC base_pc; wr_ev nextPC successor_pc; wr_ev target value;
  seen tag (did_execute s) reg_call].
Definition guarded_log s p :=
  sample_log tag s p ++ count_trace s ++ guarded_active_log (ready s) ++ retire_log tag s.

Local Ltac guard_called := eapply record_called;
  [repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal] | ].

Lemma guarded_active mem s p (H : Start mem s p) :
 run mem s (guarded_run_hart_active guard_effect 0) =
 Some (successful, did_execute s, guarded_active_log s).
Proof.
  pose proof (loaded_word _ _ _ H) as W. pose proof (start_cfg _ _ _ H) as C.
  destruct H. unfold guarded_active_log, prefetch_trace, fetch_trace,
    translate_trace, memory_trace, pmp_trace, bus_trace.
  cbn [List.app List.concat List.repeat].
  do 21 take.
  read_at_base C W.
  guard_called.
  unfold announced. take.
  take.
  guard_called.
  do 3 take.
  match goal with |- context [ext_decode ?w] =>
    replace w with linked_word by (apply bv_eq; reflexivity)
  end.
  rewrite decoded.
  do 2 take.
  eapply take_write. apply bv_eq. reflexivity.
  eapply take_write. apply bv_eq. reflexivity.
  guard_called. reflexivity.
Qed.

Theorem guarded_full mem s p (H : Start mem s p) :
 run mem s (guarded_try_step guard_effect 0 false) = Some (false, final s, guarded_log s p).
Proof.
  pose proof (guarded_active _ _ _ (ready_start _ _ _ H)) as A.
  assert (S : run mem s (guarded_update_mip guard_effect tt) =
              Some (tt, rsample s, sample_log tag s p)) by exact (sampled_log tag _ _ _ H).
  unfold guarded_try_step, guarded_log, count_trace, retire_log.
  cbv beta iota zeta delta [Defs.bind0].
  refine (combine_pair S _ _ _ _ _ _).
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
  take. guard_called. do 2 take.
  eapply take_write. apply bv_eq. reflexivity.
  eapply take_write. reflexivity.
  take. guard_called. reflexivity.
Qed.
End GuardedExecution.

Definition announce_tag (test : forall n : Z, mword n -> bool) (n : Z) (w : mword n) :=
  if test n w then x29 else x28.
Definition announcement_label (e : event) : option bool :=
  match e with
  | IEvent (RegRead (R_bitvector_64 x28) None) _ => Some false
  | IEvent (RegRead (R_bitvector_64 x29) None) _ => Some true
  | _ => None
  end.
Definition announcements (es : list event) : list bool :=
  List.flat_map (fun e => match announcement_label e with Some b => [b] | None => [] end) es.
Definition drop_announcement (es : list event) : list event :=
  List.filter (fun e => match announcement_label e with Some _ => false | None => true end) es.

Lemma guarded_projection s p f test :
  let es := guarded_log (bit_tag f) (announce_tag test) s p in
  drop_announcement es = full_log (bit_tag f) s p /\
  announcements es = [test 32 linked_word].
Proof.
  cbv zeta. unfold guarded_log, guarded_active_log, full_log, sample_log, active_log,
    retire_log, seen, bit_tag, announced, announce_tag.
  destruct p; cbn [List.app];
  repeat match goal with |- context [if f ?c then x31 else x30] => destruct (f c) end;
  destruct (test 32 linked_word); split; reflexivity.
Qed.

Theorem guarded_exact_sites mem s p (H : Start mem s p) :
  (forall n, unmarked n -> ~ List.In n hook_names) /\
  guarded_try_step guard_silent = rv64d.try_step /\
  Maximal mem s (rv64d.try_step 0 false) false (final s) (step_trace s p) /\
  forall (barrier : M unit) (f : Call -> bool) (test : forall n : Z, mword n -> bool),
  let m := guarded_try_step (guard_effect (bit_tag f) (announce_tag test) barrier) 0 false in
  exists es, run mem s m = Some (false, final s, es) /\
  Maximal mem s m false (final s) es /\
  announcements es = [test 32 linked_word] /\
  drop_announcement es = full_log (bit_tag f) s p /\
  drop (drop_announcement es) = step_trace s p /\
  bits (drop_announcement es) = List.map f (predicted p).
Proof.
  split. exact graph_coverage. split. exact erase_guarded_try_step.
  split. exact (proj1 (maximal_step _ _ _ H)).
  intros barrier f test m.
  exists (guarded_log (bit_tag f) (announce_tag test) s p).
  pose proof (guarded_full (bit_tag f) (announce_tag test) barrier _ _ _ H) as E.
  split. exact E. split. exact (run_maximal _ _ _ _ _ _ E).
  destruct (guarded_projection s p f test) as [D A]. split. exact A.
  rewrite D. split. reflexivity. split. exact (proj2 (project s p f)). exact (proj1 (project s p f)).
Qed.

Check guarded_active.
Print Assumptions guarded_active.
Check guarded_full.
Print Assumptions guarded_full.
Check guarded_projection.
Print Assumptions guarded_projection.
Check guarded_exact_sites.
Print Assumptions guarded_exact_sites.
