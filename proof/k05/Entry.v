From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Linked Fixture.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.



Definition rd_ev (r : register) (v : type_of_register r) : iEvent (fun _ => exception) :=
  IEvent (RegRead r None) v.
Definition wr_ev (r : register) (v : type_of_register r) : iEvent (fun _ => exception) :=
  IEvent (RegWrite r None v) tt.
Definition at_reg (s : regstate) (r : register) := rd_ev r (register_lookup r s).

Definition machine_return : bool := false.
Definition mret_bits := Z_to_bv 32 0x30200073.
Definition addi_bits := Z_to_bv 32 0x02a00293.
Definition addi := ITYPE (Z_to_bv 12 42, Regidx (Z_to_bv 5 0), Regidx (Z_to_bv 5 5), ADDI).
Definition result_x5 := Z_to_bv 64 42.
Definition successful priv reentrant bits inst := Step_Execute (Retire_Success tt,
  {| instr_info_fetch_privilege := priv;
     instr_info_fetch_trigger_reentrance := reentrant;
     instr_info_instbits := bits;
     instr_info_fetched_instruction := inst;
     instr_info_executed_instruction := Some inst;
     instr_info_compressed := false |}).

Definition bus_event a (bits : bv 32) : k05_event :=
  IEvent (MemRead (fetch_request a)) (inl (bits, Z_to_bv 0 0)).

Lemma take_read {A} mem s r v (k : type_of_register r -> M A) x t es :
  register_lookup r s = v ->
  run mem s (k v) = Some (x, t, es) ->
  run mem s (Next (RegRead r None) k) = Some (x, t, rd_ev r v :: es).
Proof. intros <- H. cbn [run answer]. rewrite H. reflexivity. Qed.

Lemma take_write {A} mem s r v w (k : unit -> M A) x t es :
  w = v ->
  run mem (register_set r v s) (k tt) = Some (x, t, es) ->
  run mem s (Next (RegWrite r None w) k) = Some (x, t, wr_ev r v :: es).
Proof. intros -> H. cbn [run answer]. rewrite H. reflexivity. Qed.


Lemma take_mret {A} other s (k : _ -> M A) x t es :
  run (loaded other) s (k (inl (mret_bits, Z_to_bv 0 0))) = Some (x,t,es) ->
  run (loaded other) s (Next (MemRead (fetch_request 0x80000000)) k) =
    Some (x,t,bus_event 0x80000000 mret_bits :: es).
Proof. intro H. cbn [run answer]. change (prepend (bus_event 0x80000000 mret_bits)
  (run (loaded other) s (k (inl (mret_bits, Z_to_bv 0 0)))) = Some (x,t,bus_event 0x80000000 mret_bits :: es)). rewrite H. reflexivity. Qed.

Lemma take_addi {A} other s (k : _ -> M A) x t es :
  run (loaded other) s (k (inl (addi_bits, Z_to_bv 0 0))) = Some (x,t,es) ->
  run (loaded other) s (Next (MemRead (fetch_request 0x80001000)) k) =
    Some (x,t,bus_event 0x80001000 addi_bits :: es).
Proof. intro H. cbn [run answer]. change (prepend (bus_event 0x80001000 addi_bits)
  (run (loaded other) s (k (inl (addi_bits, Z_to_bv 0 0)))) = Some (x,t,bus_event 0x80001000 addi_bits :: es)). rewrite H. reflexivity. Qed.

Definition rsample s := register_set mip (pending_word true) s.
Definition sample_trace (s : regstate) (p : bool) :=
  [rd_ev mip (pending_word p); at_reg s mtime; rd_ev mtimecmp (Z_to_bv 64 0);
   rd_ev mip (pending_word p); rd_ev msip (Z_to_bv 32 0);
   wr_ev mip (pending_word true); rd_ev mip (pending_word true)] ++
  if p then [] else [at_reg s hgeie; rd_ev mip (pending_word true)].

Lemma timer_due (tm : bv 64) : @zopz0zIzJ_u 64 (Z_to_bv 64 0) tm = true.
Proof.
  change ((0 <=? Z.of_N (Z.to_N (bv_unsigned tm))) = true).
  apply Z.leb_le. lia.
Qed.

Local Ltac take := eapply take_read; [first [reflexivity | eassumption] | ].

Local Ltac put := eapply take_write; [first [reflexivity | apply bv_eq; reflexivity] | ].

Definition ready s := register_set minstret_increment true (rsample s).
Definition successor (x : bv 64) := Z_to_bv 64 (bv_unsigned x + 1).
Definition count_trace s :=
 [at_reg s cur_privilege; rd_ev mcountinhibit (Z_to_bv 32 0);
  at_reg s minstretcfg; wr_ev minstret_increment true; rd_ev hart_state (HART_ACTIVE tt)].

Definition protection_trace (s : regstate) (second : bool) :=
 let cfg := at_reg s pmpcfg_n in
 let addr := at_reg s pmpaddr_n in
 [cfg; cfg; addr] ++
 if second then [] else List.concat (List.repeat [cfg; addr; cfg; cfg; addr] 15).

Definition translate_trace s :=
 [at_reg s senvcfg; at_reg s menvcfg; at_reg s senvcfg; at_reg s cur_privilege].
Definition memory_trace s second :=
 [rd_ev pma_regions k03_regions] ++ protection_trace s second ++
 [at_reg s mhartid; at_reg s htif_tohost_base;
  if second then bus_event 0x80001000 addi_bits else bus_event 0x80000000 mret_bits].
Definition fetch_trace s second :=
 List.repeat (at_reg s PC) 7 ++ [at_reg s mstatus; at_reg s cur_privilege] ++
 translate_trace s ++ memory_trace s second.
Definition prefetch_trace s (reentrant : bool) :=
 [at_reg s cur_privilege; at_reg s cur_privilege; rd_ev mie (Z_to_bv 64 0);
  at_reg s cur_privilege; at_reg s PC; at_reg s cur_privilege; at_reg s cur_privilege] ++
 if reentrant then [at_reg s mstatus] else [].
Definition before_execute s pc :=
 [at_reg s PC; at_reg s cur_privilege; at_reg s PC; at_reg s cur_privilege;
  rd_ev elp (Z_to_bv 1 0); at_reg s PC; wr_ev nextPC pc].

(* Every write, including overwritten values, is retained in both the
   functional register file and the ordered effect list. *)
Definition mpie_status (alt : bool) :=
  if alt then Z_to_bv 64 0x200001880 else after_status.
Definition after_return alt s target :=
 let t := register_set mstatus (initial_status alt) s in
 let t := register_set mstatus (mpie_status alt) t in
 let t := register_set cur_privilege (destination alt) t in
 let t := register_set mstatus after_status t in
 let t := register_set mstatus after_status t in
 let t := if alt then t else register_set mstatus after_status t in
 register_set nextPC target t.
Definition mret_trace alt target :=
 let st := rd_ev mstatus (initial_status alt) in
 let mp := rd_ev mstatus (mpie_status alt) in
 let final := rd_ev mstatus after_status in
 let priv := rd_ev cur_privilege (destination alt) in
 [rd_ev cur_privilege Machine; rd_ev cur_privilege Machine; st; st;
  wr_ev mstatus (initial_status alt); st; wr_ev mstatus (mpie_status alt); mp; mp] ++
 (if alt then [] else [mp]) ++
 [wr_ev cur_privilege (destination alt); mp; rd_ev misa (Z_to_bv 64 0x8000000000100100);
  wr_ev mstatus after_status; final; wr_ev mstatus after_status; priv] ++
 (if alt then [] else [final; wr_ev mstatus after_status]) ++
 [priv; final; priv; rd_ev mepc target; wr_ev nextPC target].

Definition first_active alt s := after_return alt (register_set nextPC trap_pc (ready s)) user_pc.
Definition second_active s := register_set x5 result_x5 (register_set nextPC successor_pc (ready s)).
Definition first_active_trace alt s :=
 prefetch_trace s true ++ fetch_trace s false ++ before_execute s trap_pc ++ mret_trace alt user_pc.
Definition second_active_trace alt s :=
 prefetch_trace s alt ++ fetch_trace s true ++ before_execute s successor_pc ++ [wr_ev x5 result_x5].
Definition commit s t pc :=
 register_set written_event_index None
 (register_set minstret (successor (register_lookup minstret s))
 (register_set PC pc t)).
Definition first alt s := commit s (first_active alt s) user_pc.
Definition second s := commit s (second_active s) successor_pc.

Definition retirement_trace s pc :=
 [rd_ev hart_state (HART_ACTIVE tt); rd_ev hart_state (HART_ACTIVE tt);
  rd_ev nextPC pc; wr_ev PC pc; rd_ev PC pc;
  rd_ev minstret_increment true; at_reg s minstret;
  wr_ev minstret (successor (register_lookup minstret s));
  wr_ev written_event_index None; rd_ev written_trigger_index None].
Definition first_trace alt s p :=
 sample_trace s p ++ count_trace s ++ first_active_trace alt (ready s) ++ retirement_trace s user_pc.
Definition second_trace alt s :=
 sample_trace s true ++ count_trace s ++ second_active_trace alt (ready s) ++ retirement_trace s successor_pc.

Lemma decoded_mret : ext_decode mret_bits = Ret (MRET tt).
Proof. vm_compute. reflexivity. Qed.
Lemma decoded_addi : ext_decode addi_bits = Ret addi.
Proof. vm_compute. repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal]. Qed.

Local Ltac prepare_trace :=
  unfold prefetch_trace, fetch_trace, translate_trace, memory_trace, protection_trace,
    before_execute;
  cbn [List.app List.concat List.repeat].
Local Ltac return_events :=
  do 4 take; put; take; put; do 2 take; try take;
  put; do 2 take; put; take; put; take;
  try (take; put); do 4 take.

(* Vary only mepc at the generated MRET clause. This does not put the
   modified state in Start or assert that a fetch at the target succeeds. *)
Lemma mret_redirect mem alt v p (a : bv 64) :
  align_pc a = Ret a ->
  let s := register_set mepc a (register_set nextPC trap_pc (ready (profile_regs alt v p))) in
  run mem s (execute_MRET tt) = Some (Retire_Success tt, after_return alt s a, mret_trace alt a) /\
  register_lookup nextPC (after_return alt s a) = a.
Proof.
  intros aligned_pc s. split; [|destruct alt; reflexivity].
  unfold mret_trace. destruct alt; cbn [List.app]; return_events;
    rewrite aligned_pc; put; reflexivity.
Qed.

Lemma successor_target :
  successor_pc <> user_pc /\
  legalize_xepc successor_pc = Ret successor_pc /\ align_pc successor_pc = Ret successor_pc.
Proof. split; [discriminate | split; vm_compute; f_equal; apply bv_eq; reflexivity]. Qed.

Lemma active_first other alt v p :
  let s := profile_regs alt v p in
  run (loaded other) (ready s) (run_hart_active 0) =
    Some (successful Machine true mret_bits (MRET tt), first_active alt s,
          first_active_trace alt (ready s)).
Proof.
  intro s. unfold first_active_trace, mret_trace. prepare_trace.
  do 102 take. eapply take_mret. do 4 take.
  match goal with |- context [ext_decode ?w] =>
    replace w with mret_bits by (apply bv_eq; reflexivity)
  end.
  rewrite decoded_mret. do 2 take. put.
  destruct alt; cbn [List.app]; return_events; put; reflexivity.
Qed.

Lemma active_second other alt v p :
  let t := first alt (profile_regs alt v p) in
  run (loaded other) (ready t) (run_hart_active 1) =
    Some (successful (destination alt) alt addi_bits addi, second_active t,
          second_active_trace alt (ready t)).
Proof.
  intro t. unfold second_active_trace. prepare_trace.
  destruct alt; cbn [List.app]; [do 27 take | do 26 take];
    eapply take_addi; do 4 take;
    match goal with |- context [ext_decode ?w] =>
      replace w with addi_bits by (apply bv_eq; reflexivity)
    end;
    rewrite decoded_addi; do 2 take; put; put; reflexivity.
Qed.

Lemma combine {A B} {mem s} {m : M A} {x t es} (H : run mem s m = Some (x,t,es))
    (k : A -> M B) y u fs :
 run mem t (k x) = Some (y,u,fs) ->
 run mem s (Defs.bind m k) = Some (y,u,es ++ fs).
Proof. intro K. unfold Defs.bind. rewrite run_bind, H, K. reflexivity. Qed.

(* Consume exactly the listed events from the generated tree, leaving
   its actual residual computation. Each Next uses the same answer as run. *)
Inductive Prefix {A} (mem : ram) : regstate -> M A -> list k05_event -> regstate -> M A -> Prop :=
| prefix_here s m : Prefix mem s m [] s m
| prefix_next s T (e : outcome (fun _ => exception) T) (k : T -> M A) v u es t rest :
    answer mem s e = Some (v,u) ->
    Prefix mem u (k v) es t rest ->
    Prefix mem s (Next e k) (IEvent e v :: es) t rest.

Lemma resume_prefix {A} {mem s} {m : M A} {es t rest}
    (P : Prefix mem s m es t rest) {x u fs} :
  run mem t rest = Some (x,u,fs) -> run mem s m = Some (x,u,es ++ fs).
Proof.
  intro H. induction P as [|s T e k v z es t rest E P IH].
  - exact H.
  - cbn [run]. rewrite E, IH by exact H. reflexivity.
Qed.

Lemma prefix_pair {A B C} {mem s} {m : M A} {x t es} (H : run mem s m = Some (x,t,es))
    (k : A -> M B) (l : B -> M C) fs u rest :
  Prefix mem t (Defs.bind (k x) l) fs u rest ->
  Prefix mem s (Defs.bind (Defs.bind m k) l) (es ++ fs) u rest.
Proof.
  revert s es H. induction m as [a | T e c IH]; intros s es H P; cbn [run] in H.
  - inversion H; subst. exact P.
  - destruct (answer mem s e) as [[v z]|] eqn:E; [|discriminate].
    destruct (run mem z (c v)) as [[[b t'] bs]|] eqn:R; [|discriminate].
    cbn [prepend] in H. inversion H; subst.
    eapply prefix_next; [exact E |]. exact (IH v z bs R P).
Qed.

Lemma combine_pair {A B C} {mem s} {m : M A} {x t es} (H : run mem s m = Some (x,t,es))
    (k : A -> M B) (l : B -> M C) y u fs :
 run mem t (Defs.bind (k x) l) = Some (y,u,fs) ->
 run mem s (Defs.bind (Defs.bind m k) l) = Some (y,u,es ++ fs).
Proof.
  intro E. pose proof (prefix_pair H k l [] t _ (prefix_here _ _ _)) as P.
  rewrite List.app_nil_r in P. exact (resume_prefix P E).
Qed.

Lemma sampled mem s p
  (C : register_lookup mtimecmp s = Z_to_bv 64 0)
  (I : register_lookup msip s = Z_to_bv 32 0)
  (P : register_lookup mip s = pending_word p) :
  run mem s (update_mip tt) = Some (tt, rsample s, sample_trace s p).
Proof.
  unfold sample_trace. cbn [List.app]. do 5 take. rewrite timer_due.
  destruct s, p; put; reflexivity.
Qed.

Local Ltac retire :=
  do 3 take; put; do 3 take; put; put; take; reflexivity.

Definition ActiveCut mem s p n result active_state pc :=
  exists k : Step -> M bool,
    Prefix mem s (try_step n false) (sample_trace s p ++ count_trace s)
      (ready s) (Defs.bind (run_hart_active n) k) /\
    run mem active_state (k result) =
      Some (false,commit s active_state pc,retirement_trace s pc).

(* Consume the five count and hart events after update_mip. The last
   read selects the active branch and fixes k to its continuation. *)
Local Ltac expose_active sample :=
  unfold ActiveCut, try_step, count_trace, retirement_trace;
  cbv beta iota zeta delta [Defs.bind0];
  eexists; split; [refine (prefix_pair sample _ _ _ _ _ _);
                   do 5 (eapply prefix_next; [reflexivity |]); apply prefix_here |].

Lemma cut_first other alt v p :
  let s := profile_regs alt v p in
  ActiveCut (loaded other) s p 0 (successful Machine true mret_bits (MRET tt))
    (first_active alt s) user_pc.
Proof.
  intro s. expose_active (sampled (loaded other) s p eq_refl eq_refl eq_refl).
  destruct alt; retire.
Qed.

Lemma cut_second other alt v p :
  let t := first alt (profile_regs alt v p) in
  ActiveCut (loaded other) t true 1 (successful (destination alt) alt addi_bits addi)
    (second_active t) successor_pc.
Proof.
  intro t. destruct alt;
    expose_active (sampled (loaded other) t true eq_refl eq_refl eq_refl); retire.
Qed.

Lemma execute_first other alt v p :
  let s := profile_regs alt v p in
  run (loaded other) s (try_step 0 false) =
    Some (false,first alt s,first_trace alt s p).
Proof.
  intro s. unfold first_trace. rewrite List.app_assoc.
  destruct (cut_first other alt v p) as [k [P K]].
  exact (resume_prefix P (combine (active_first other alt v p) k _ _ _ K)).
Qed.

Lemma execute_second other alt v p :
  let t := first alt (profile_regs alt v p) in
  run (loaded other) t (try_step 1 false) =
    Some (false,second t,second_trace alt t).
Proof.
  intro t. unfold second_trace. rewrite List.app_assoc.
  destruct (cut_second other alt v p) as [k [P K]].
  exact (resume_prefix P (combine (active_second other alt v p) k _ _ _ K)).
Qed.

(* These read-only queries give separate cut points in the same full
   execution. They do not contribute a third step or modify the trace. *)
Record FetchSites mem s second_call pc priv bits : Prop := {
  at_pc : register_lookup PC s = pc;
  at_priv : register_lookup cur_privilege s = priv;
  masked : run mem s (dispatchInterrupt priv) = Some (None,s,[rd_ev mie (Z_to_bv 64 0)]);
  implicit : effectivePrivilege (InstructionFetch tt) (register_lookup mstatus s) priv = Ret priv;
  bare : satp_mode priv = Ret Bare;
  aligned : is_aligned_vaddr (Virtaddr pc) 4 = true /\
    is_aligned_paddr (Physaddr pc) 4 = true /\ currentlyEnabled Ext_Ziccif = Ret true;
  translated : run mem s (translateAddr (Virtaddr pc) (InstructionFetch tt) priv) =
    Some (Ok (Physaddr pc, PBMT_PMA, tt), s, translate_trace s);
  pmp : run mem s (pmpCheck (Physaddr pc) 4 (InstructionFetch tt) priv) =
    Some (None,s,protection_trace s second_call);
  pma : run mem s (check_pma_with_pmp_priority (InstructionFetch tt) PBMT_PMA priv (Physaddr pc) 4 false) =
    Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit;
                Phys_Mem_Access_Info_granule_size_exp := 0 |}, s, [rd_ev pma_regions k03_regions]);
  unsplit : split_misaligned (Physaddr pc) 4 0 CannotSplit = Ret (1, 4) /\
    misaligned_order 1 = (0, 0, 1);
  bus : run mem s (checked_mem_read (InstructionFetch tt) PBMT_PMA priv
                    (Physaddr pc) 4 false false false false) =
    Some (Ok (bits, tt), s, memory_trace s second_call);
  fetched : run mem s (fetch tt) = Some (F_Base bits,s,fetch_trace s second_call)
}.

Lemma fetch_sites other alt v p :
  let s := profile_regs alt v p in
  FetchSites (loaded other) (ready s) false base_pc Machine mret_bits /\
  FetchSites (loaded other) (ready (first alt s)) true user_pc (destination alt) addi_bits.
Proof.
  intro s. split; [|destruct alt]; constructor; repeat split.
Qed.

Definition environment_call (alt : bool) := if alt then E_M_EnvCall tt else E_U_EnvCall tt.
Record Boundary mem s t alt pc : Prop := {
  active_hart : register_lookup hart_state t = HART_ACTIVE tt;
  committed : register_lookup PC t = pc /\ register_lookup nextPC t = pc;
  privilege : register_lookup cur_privilege t = destination alt;
  status_at_return : register_lookup mstatus t = after_status;
  mtimer : register_lookup mip t = pending_word true;
  retire_flag : register_lookup minstret_increment t = true;
  retired_count : bv_unsigned (register_lookup minstret t) =
    (bv_unsigned (register_lookup minstret s) + 1) mod 18446744073709551616;
  cleared : register_lookup written_trigger_index t = None /\
    register_lookup written_event_index t = None;
  aliases : CounterAliases mem t;
  boundary_masked : run mem t (dispatchInterrupt (register_lookup cur_privilege t)) =
    Some (None,t,[rd_ev mie (Z_to_bv 64 0)]);
  cause : bv_unsigned (exceptionType_bits_forwards (environment_call alt)) = (if alt then 11 else 8);
  delegated : run mem t (exception_delegatee (environment_call alt) (register_lookup cur_privilege t)) =
    Some (Machine,t,[at_reg t medeleg; at_reg t hedeleg]);
  direct : forall w, run mem t (prepare_trap_vector Machine w) = Some (trap_pc,t,[rd_ev mtvec trap_pc])
}.

Lemma boundaries mem alt v p :
  let s := profile_regs alt v p in let t := first alt s in
  Boundary mem s t alt user_pc /\ Boundary mem t (second t) alt successor_pc.
Proof.
  intros s t. destruct alt; split; constructor;
    first [reflexivity | split; reflexivity | apply counter_aliases; reflexivity |
           intro w; reflexivity].
Qed.

Definition frame s t changed := forall r,
  ~ In r changed -> register_lookup r t = register_lookup r s.
Definition first_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_bitvector_64 mip; R_bitvector_64 minstret;
   R_bool minstret_increment; R_Privilege cur_privilege; R_bitvector_64 mstatus].
Definition second_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_bitvector_64 x5; R_bitvector_64 minstret].

Lemma frames alt v p :
  let s := profile_regs alt v p in let t := first alt s in
  frame s t first_changes /\ frame t (second t) second_changes.
Proof.
  intros s t. destruct alt; split; intros r;
    destruct r as [r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r]; try reflexivity.
  all: destruct r; intro N; first [reflexivity |
    exfalso; apply N; cbn [In first_changes second_changes]; repeat first [left; reflexivity | right]].
Qed.

(* Sequence the actual calls with a single external memory and no intervening
   tick. The exact intermediate state is also exposed for the probes. *)
Definition pair_program := Defs.bind (try_step 0 false) (fun r =>
  Defs.bind (try_step 1 false) (fun q => returnM (r,q))).

Record Observed alt mem s p : Prop := {
  fetch_observations : FetchSites mem (ready s) false base_pc Machine mret_bits /\
    FetchSites mem (ready (first alt s)) true user_pc (destination alt) addi_bits;
  mret_cut : ActiveCut mem s p 0 (successful Machine true mret_bits (MRET tt))
    (first_active alt s) user_pc;
  addi_cut : let t := first alt s in
    ActiveCut mem t true 1 (successful (destination alt) alt addi_bits addi)
      (second_active t) successor_pc;
  active_mret : run mem (ready s) (run_hart_active 0) =
    Some (successful Machine true mret_bits (MRET tt), first_active alt s,
          first_active_trace alt (ready s));
  active_addi : let t := first alt s in
    run mem (ready t) (run_hart_active 1) =
      Some (successful (destination alt) alt addi_bits addi, second_active t,
            second_active_trace alt (ready t));
  mret_complete : run mem s (try_step 0 false) =
    Some (false,first alt s,first_trace alt s p);
  addi_complete : let t := first alt s in
    run mem t (try_step 1 false) = Some (false,second t,second_trace alt t);
  mret_maximal : Maximal mem s (try_step 0 false) false (first alt s) (first_trace alt s p);
  addi_maximal : let t := first alt s in
    Maximal mem t (try_step 1 false) false (second t) (second_trace alt t);
  both_maximal : let t := first alt s in
    Maximal mem s pair_program (false,false) (second t) (first_trace alt s p ++ second_trace alt t);
  counts : List.length (first_trace alt s p) =
    (if alt then (if p then 153 else 155) else (if p then 156 else 158))%nat /\
    List.length (second_trace alt (first alt s)) = (if alt then 58 else 57)%nat;
  return_state : let t := first alt s in
    Boundary mem s t alt user_pc /\ Boundary mem t (second t) alt successor_pc;
  exact_frame : let t := first alt s in
    frame s t first_changes /\ frame t (second t) second_changes;
  effects : let t := first alt s in
    register_lookup PC t = register_lookup mepc s /\
    register_lookup x5 t = register_lookup x5 s /\
    register_lookup x5 (second t) = result_x5
}.

Lemma returned {A} mem s (x : A) : run mem s (returnM x) = Some (x,s,[]).
Proof. reflexivity. Qed.

Theorem two_steps alt other v p mem s :
  Start alt other v p mem s -> Observed alt mem s p.
Proof.
  intros [_ [-> ->]]. constructor.
  - apply fetch_sites.
  - apply cut_first.
  - apply cut_second.
  - apply active_first.
  - apply active_second.
  - apply execute_first.
  - apply execute_second.
  - apply run_maximal. apply execute_first.
  - apply run_maximal. apply execute_second.
  - apply run_maximal. unfold pair_program, Defs.bind.
    rewrite run_bind, (execute_first other alt v p).
    rewrite run_bind, (execute_second other alt v p).
    rewrite returned, List.app_nil_r. reflexivity.
  - destruct alt,p; split; reflexivity.
  - apply boundaries.
  - apply frames.
  - destruct alt; repeat split.
Qed.

(* The MPP switch changes only initial storage. Re-evaluate the generated
   active call at the exact cut used in execute_second, on the successor
   returned by the first full step. Project from its actual instr_info. *)
Definition fetch_info mem s index :=
  match run mem (ready s) (run_hart_active index) with
  | Some (Step_Execute (Retire_Success tt, info),_,_) => Some info
  | _ => None
  end.
Definition actual_second_privilege alt p :=
  match run witness_mem (witness_regs alt p) (try_step 0 false) with
  | Some (false,t,_) => option_map instr_info_fetch_privilege (fetch_info witness_mem t 1)
  | _ => None
  end.

Definition witness_boundary s pc priv x count :=
  bv_unsigned (register_lookup PC s) = pc /\
  register_lookup cur_privilege s = priv /\
  bv_unsigned (register_lookup x5 s) = x /\
  bv_unsigned (register_lookup x6 s) = 6 /\
  bv_unsigned (register_lookup minstret s) = count /\
  bv_unsigned (register_lookup mcycle s) = 17 /\
  bv_unsigned (register_lookup mtime s) = 0 /\
  bv_unsigned (register_lookup mip s) = 128 /\
  bv_unsigned (register_lookup mtvec s) = 0x80000004.

Theorem witness_retired alt p :
  let s := witness_regs alt p in
  let t := first alt s in
  Observed alt witness_mem s p /\
  witness_boundary t 0x80001000 (destination alt) 5 0 /\
  witness_boundary (second t) 0x80001004 (destination alt) 42 1 /\
  actual_second_privilege alt p = Some (destination alt).
Proof.
  intros s t. split.
  - exact (two_steps _ _ _ _ _ _ (witness_start alt p)).
  - split; [destruct alt; repeat split |].
    split; [destruct alt; repeat split |].
    unfold actual_second_privilege, fetch_info, witness_mem, witness_regs.
    rewrite (execute_first _ alt witness_words p), (active_second _ alt witness_words p).
    reflexivity.
Qed.

(* Diagnostic evaluation of each step and its read-only probes. The
   verifier compares all fields against separate literal predictions. *)
Definition flag (x : bool) : Z := if x then 1 else 0.
Definition level (priv : Privilege) := bv_unsigned (privLevel_to_bits priv).
Definition dispatch_code s :=
  match run witness_mem s (dispatchInterrupt (register_lookup cur_privilege s)) with
  | Some (None,_,_) => 0
  | Some (Some _,_,_) => 1
  | None => -1
  end.
Definition snapshot s index r t (es : list k05_event) :=
  let priv := register_lookup cur_privilege t in
  let exc := match priv with User => E_U_EnvCall tt | _ => E_M_EnvCall tt end in
  match fetch_info witness_mem s index,
        run witness_mem t (exception_delegatee exc priv) with
  | Some info, Some (target,_,_) =>
    match run witness_mem t (prepare_trap_vector target
            (Z_to_bv 64 (bv_unsigned (exceptionType_bits_forwards exc)))) with
    | Some (vec,_,_) =>
      [bv_unsigned (register_lookup PC s); level (instr_info_fetch_privilege info);
       flag (instr_info_fetch_trigger_reentrance info); bv_unsigned (instr_info_instbits info);
       dispatch_code (ready s); bv_unsigned (register_lookup PC t); level priv;
       bv_unsigned (register_lookup x5 t); bv_unsigned (register_lookup x6 t);
       bv_unsigned (register_lookup minstret t); bv_unsigned (register_lookup mcycle t);
       bv_unsigned (register_lookup mtime t); bv_unsigned (register_lookup mip t);
       bv_unsigned (register_lookup mstatus t); dispatch_code t; level target;
       bv_unsigned vec; flag r; Z.of_nat (List.length es)]
    | None => []
    end
  | _,_ => []
  end.
Definition summary alt p :=
  let s := witness_regs alt p in
  match run witness_mem s (try_step 0 false) with
  | Some (r,t,es) =>
    match run witness_mem t (try_step 1 false) with
    | Some (q,u,fs) =>
        bv_unsigned (register_lookup mip s) :: (snapshot s 0 r t es ++ snapshot t 1 q u fs)
    | None => []
    end
  | None => []
  end.

Set Printing Depth 10000.
Eval vm_compute in summary machine_return false.
Eval vm_compute in summary machine_return true.
Check two_steps.
Check witness_retired.

Print Assumptions take_read.
Print Assumptions take_write.
Print Assumptions take_mret.
Print Assumptions take_addi.
Print Assumptions timer_due.
Print Assumptions decoded_mret.
Print Assumptions decoded_addi.
Print Assumptions mret_redirect.
Print Assumptions successor_target.
Print Assumptions active_first.
Print Assumptions active_second.
Print Assumptions combine.
Print Assumptions resume_prefix.
Print Assumptions prefix_pair.
Print Assumptions combine_pair.
Print Assumptions sampled.
Print Assumptions cut_first.
Print Assumptions cut_second.
Print Assumptions execute_first.
Print Assumptions execute_second.
Print Assumptions fetch_sites.
Print Assumptions boundaries.
Print Assumptions frames.
Print Assumptions returned.
Print Assumptions two_steps.
Print Assumptions witness_retired.
