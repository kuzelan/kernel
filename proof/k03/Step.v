From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K03 Require Import Effects Linked Start.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.
From K03 Require Import Witness.

Definition rd_ev (r : register) (v : type_of_register r) : iEvent (fun _ => exception) :=
  IEvent (RegRead r None) v.
Definition wr_ev (r : register) (v : type_of_register r) : iEvent (fun _ => exception) :=
  IEvent (RegWrite r None v) tt.
Definition at_reg (s : regstate) (r : register) := rd_ev r (register_lookup r s).
Definition bus_event : iEvent (fun _ => exception) := IEvent (MemRead fetch_request) (inl (linked_word, Z_to_bv 0 0)).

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

Lemma take_fetch {A} mem s (k : _ -> M A) x t es :
  Z_to_bv 32 (read_le32 mem 0x80000000) = linked_word ->
  run mem s (k (inl (linked_word, Z_to_bv 0 0))) = Some (x, t, es) ->
  run mem s (Next (MemRead fetch_request) k) = Some (x, t, bus_event :: es).
Proof.
  intros H K. cbn [run answer]. unfold bus_event.
  change (prepend (IEvent (MemRead fetch_request)
                 (inl (Z_to_bv 32 (read_le32 mem 0x80000000), Z_to_bv 0 0)))
     (run mem s (k (inl (Z_to_bv 32 (read_le32 mem 0x80000000), Z_to_bv 0 0)))) = Some (x,t,bus_event :: es)).
  rewrite H, K. reflexivity.
Qed.

Definition status := Z_to_bv 64 0x200000000.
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

Lemma update mem s p (H : Start mem s p) :
 run mem s (update_mip tt) = Some (tt, rsample s, sample_trace s p).
Proof.
  destruct H. unfold sample_trace. cbn [List.app].
  do 5 take.
  rewrite timer_due.
  destruct s, p; eapply take_write; [apply bv_eq; reflexivity | | apply bv_eq; reflexivity | ];
    reflexivity.
Qed.

Definition pmp_trace s :=
 let cfg := at_reg s pmpcfg_n in
 let addr := at_reg s pmpaddr_n in
 [cfg; cfg; addr] ++ List.concat (List.repeat [cfg; addr; cfg; cfg; addr] 15).

Lemma pmp_off mem s p (H : Start mem s p) :
  run mem s (pmpCheck (Physaddr base_pc) 4 (InstructionFetch tt) Machine) =
  Some (None,s,pmp_trace s).
Proof.
  pose proof (start_cfg _ _ _ H) as C.
  unfold pmp_trace. cbn [List.app List.concat List.repeat].
  take. take. take.
  rewrite (C 0 ltac:(lia)).
  do 15 (do 5 take; rewrite C by (split; [vm_compute; discriminate | reflexivity])).
  reflexivity.
Qed.

Lemma host_outside (a : mword 64) (b : option (mword 64)) :
  a = base_pc -> ordinary_at_entry b ->
  match b with
  | None => false
  | Some h => andb (zopz0zI_u a (add_vec_int h htif_tohost_size))
                   (zopz0zK_u (add_vec_int a 4) h)
  end = false.
Proof.
  intros -> H. destruct b as [b|]; [|reflexivity].
  cbn [ordinary_at_entry] in H.
  unfold zopz0zI_u, zopz0zK_u.
  change (uint (@add_vec_int 64 base_pc 4)) with 0x80000004.
  change (@uint 64 base_pc) with 0x80000000.
  change (@uint 64 b) with (Z.of_N (Z.to_N (bv_unsigned b))).
  pose proof (bv_unsigned_in_range 64 b) as Hb.
  change (0 <= bv_unsigned b < 18446744073709551616) in Hb.
  change (bv_unsigned b + 8 <= 0x80000000 \/ 0x80000004 <= bv_unsigned b) in H.
  rewrite Z2N.id by (exact (proj1 Hb)).
  destruct H as [H|H].
  - apply Bool.andb_false_iff. left. apply Z.ltb_ge.
    change (@uint 64 (add_vec_int b htif_tohost_size))
       with (Z.of_N (Z.to_N (bv_unsigned (Z_to_bv 64 (bv_unsigned b + 8))))).
    rewrite Z_to_bv_small by (change (bv_modulus 64) with 18446744073709551616; lia).
    rewrite Z2N.id by lia. lia.
  - apply Bool.andb_false_iff. right. rewrite Z.gtb_ltb. apply Z.ltb_ge. lia.
Qed.

Definition translate_trace s :=
 [at_reg s senvcfg; at_reg s menvcfg; at_reg s senvcfg;
  rd_ev cur_privilege Machine].
Definition bus_trace s :=
 [at_reg s mhartid; at_reg s htif_tohost_base; bus_event].
Definition memory_trace s := [rd_ev pma_regions k03_regions] ++ pmp_trace s ++ bus_trace s.

(* Replay the same physical read at the memory, fetch and hart boundaries.
   The first PMP iteration reads three registers. Each subsequent one
   also reads the preceding address and configuration. *)
Local Ltac read_at_base C W :=
  take;
  do 3 take; rewrite C by lia;
  do 15 (do 5 take; rewrite C by (split; [vm_compute; discriminate | reflexivity]));
  take;
  match goal with
  | |- context[if Z.geb ?n 4095 then false else ?b] =>
      replace (if Z.geb n 4095 then false else b) with false by
        (destruct (Z.geb n 4095); reflexivity)
  end;
  take;
  rewrite host_outside by first [apply bv_eq; reflexivity | assumption];
  eapply take_fetch; [exact W | ].

Lemma checked_mem mem s p (H : Start mem s p) :
 run mem s (checked_mem_read (InstructionFetch tt) PBMT_PMA Machine
                  (Physaddr base_pc) 4 false false false false) =
  Some (Ok (linked_word, tt), s, memory_trace s).
Proof.
  pose proof (loaded_word _ _ _ H) as W. pose proof (start_cfg _ _ _ H) as C.
  destruct H. unfold memory_trace, pmp_trace, bus_trace.
  cbn [List.app List.concat List.repeat].
  read_at_base C W. reflexivity.
Qed.

Lemma translated mem s p (H : Start mem s p) :
 run mem s (translateAddr (Virtaddr base_pc) (InstructionFetch tt) Machine) =
  Some (Ok (Physaddr base_pc, PBMT_PMA, tt), s, translate_trace s).
Proof.
  destruct H. unfold translate_trace.
  do 4 take. reflexivity.
Qed.

Definition fetch_trace s :=
  List.repeat (rd_ev PC base_pc) 7 ++
  [rd_ev mstatus status; rd_ev cur_privilege Machine] ++
  translate_trace s ++ memory_trace s.

Lemma fetched mem s p (H : Start mem s p) :
 run mem s (fetch tt) = Some (F_Base linked_word,s,fetch_trace s).
Proof.
  pose proof (loaded_word _ _ _ H) as W. pose proof (start_cfg _ _ _ H) as C.
  destruct H. unfold fetch_trace, translate_trace, memory_trace, pmp_trace, bus_trace.
  cbn [List.app List.concat List.repeat].
  do 13 take.
  read_at_base C W. reflexivity.
Qed.

(* Expected write event for the two builds. Both execute and the complete
   step must produce this exact event from the supplied bytes. *)
Definition target : register_bitvector_64 := if bv_unsigned linked_rd =? 5 then x5 else x6.
Definition value := Z_to_bv 64 42.
Definition addi := ITYPE (Z_to_bv 12 42, Regidx (Z_to_bv 5 0), Regidx linked_rd, ADDI).
Definition successful := Step_Execute (Retire_Success tt,
  {| instr_info_fetch_privilege := Machine;
     instr_info_fetch_trigger_reentrance := true;
     instr_info_instbits := linked_word;
     instr_info_fetched_instruction := addi;
     instr_info_executed_instruction := Some addi;
     instr_info_compressed := false |}).
Definition did_execute s := register_set target value (register_set nextPC successor_pc s).
Definition prefetch_trace :=
 [rd_ev cur_privilege Machine; rd_ev cur_privilege Machine; rd_ev mie (Z_to_bv 64 0);
  rd_ev cur_privilege Machine; rd_ev PC base_pc; rd_ev cur_privilege Machine;
  rd_ev cur_privilege Machine; rd_ev mstatus status].
Definition execute_trace :=
 [rd_ev PC base_pc; rd_ev cur_privilege Machine; rd_ev PC base_pc; rd_ev cur_privilege Machine;
  rd_ev elp (Z_to_bv 1 0); rd_ev PC base_pc; wr_ev nextPC successor_pc; wr_ev target value].
Definition active_trace s := prefetch_trace ++ fetch_trace s ++ execute_trace.

Lemma decoded : ext_decode linked_word = Ret addi.
Proof.
  vm_compute. repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Qed.

Lemma executed mem s :
 run mem s (execute addi) =
 Some (Retire_Success tt, register_set target value s, [wr_ev target value]).
Proof. eapply take_write. apply bv_eq. reflexivity. reflexivity. Qed.

Lemma active mem s p (H : Start mem s p) :
 run mem s (run_hart_active 0) = Some (successful, did_execute s, active_trace s).
Proof.
  pose proof (loaded_word _ _ _ H) as W. pose proof (start_cfg _ _ _ H) as C.
  destruct H. unfold active_trace, prefetch_trace, execute_trace, fetch_trace,
    translate_trace, memory_trace, pmp_trace, bus_trace.
  cbn [List.app List.concat List.repeat].
  do 21 take.
  read_at_base C W.
  do 4 take.
  match goal with |- context [ext_decode ?w] =>
    replace w with linked_word by (apply bv_eq; reflexivity)
  end.
  rewrite decoded.
  do 2 take.
  eapply take_write. apply bv_eq. reflexivity.
  eapply take_write. apply bv_eq. reflexivity.
  reflexivity.
Qed.


Definition ready s := register_set minstret_increment true (rsample s).
Definition successor (x : bv 64) := Z_to_bv 64 (bv_unsigned x + 1).
Definition final s :=
 register_set written_event_index None
 (register_set minstret (successor (register_lookup minstret s))
 (register_set PC successor_pc (did_execute (ready s)))).

Definition count_trace s :=
 [rd_ev cur_privilege Machine; rd_ev mcountinhibit (Z_to_bv 32 0);
  at_reg s minstretcfg; wr_ev minstret_increment true; rd_ev hart_state (HART_ACTIVE tt)].

Definition retirement_trace s :=
 [rd_ev hart_state (HART_ACTIVE tt); rd_ev hart_state (HART_ACTIVE tt);
  rd_ev nextPC successor_pc; wr_ev PC successor_pc; rd_ev PC successor_pc;
  rd_ev minstret_increment true; at_reg s minstret;
  wr_ev minstret (successor (register_lookup minstret s));
  wr_ev written_event_index None; rd_ev written_trigger_index None].
Definition step_trace s p :=
 sample_trace s p ++ count_trace s ++ active_trace (ready s) ++ retirement_trace s.

Lemma combine {A B} {mem s} {m : M A} {x t es} (H : run mem s m = Some (x,t,es))
    (k : A -> M B) y u fs :
 run mem t (k x) = Some (y,u,fs) ->
 run mem s (Defs.bind m k) = Some (y,u,es ++ fs).
Proof. intro K. unfold Defs.bind. rewrite run_bind, H, K. reflexivity. Qed.

Lemma combine_pair {A B C} {mem s} {m : M A} {x t es} (H : run mem s m = Some (x,t,es))
    (k : A -> M B) (l : B -> M C) y u fs :
 run mem t (Defs.bind (k x) l) = Some (y,u,fs) ->
 run mem s (Defs.bind (Defs.bind m k) l) = Some (y,u,es ++ fs).
Proof.
  intro E. unfold Defs.bind in *. rewrite run_bind, run_bind, H. rewrite run_bind in E.
  destruct (run mem t (k x)) as [[[b v] bs]|]; [|discriminate].
  destruct (run mem v (l b)) as [[[c w] cs]|]; [|discriminate].
  inversion E. rewrite List.app_assoc. reflexivity.
Qed.

Lemma ready_start mem s p (H : Start mem s p) :
 Start mem (ready s) true.
Proof.
  destruct H. destruct s. constructor; first [reflexivity | assumption].
Qed.

Lemma step_execution mem s p (H : Start mem s p) :
 run mem s (try_step 0 false) = Some (false, final s, step_trace s p).
Proof.
  pose proof (active _ _ _ (ready_start _ _ _ H)) as A.
  unfold try_step, step_trace, count_trace, retirement_trace.
  cbv beta iota zeta delta [Defs.bind0].
  refine (combine_pair (update _ _ _ H) _ _ _ _ _ _).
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
  do 3 take.
  eapply take_write. apply bv_eq. reflexivity.
  eapply take_write. reflexivity.
  take. reflexivity.
Qed.

(* Callback bodies return unit. Check their guards and operands at the
   relevant cuts of try_step, independently of endpoint equality. *)
Definition retired (step_val : Step) :=
  match step_val with
  | Step_Execute (Retire_Success tt, _) => true
  | Step_Execute (Enter_Wait wr, _) => if wait_is_nop wr then true else false
  | _ => false
  end.

Record Sites (mem : ram) (s : regstate) (p : bool) : Prop := {
  sample_due : @zopz0zIzJ_u 64 (register_lookup mtimecmp s) (register_lookup mtime s) = true;
  sampled : run mem s (update_mip tt) = Some (tt, rsample s, sample_trace s p);
  sample_guard : @neq_vec 64 (register_lookup mip s) (register_lookup mip (rsample s)) = negb p;
  sample_csr : csr_name_map_backwards "mip"%string = Ret (Z_to_bv 12 0x344);
  sample_operand : run mem (rsample s) (read_mip IncludePlatformInterrupts) =
    Some (pending_word true, rsample s, [at_reg s hgeie; rd_ev mip (pending_word true)]);
  eligible : run mem (rsample s) (should_inc_minstret Machine) =
    Some (true, rsample s, [rd_ev mcountinhibit (Z_to_bv 32 0); at_reg s minstretcfg]);
  masked : run mem (ready s) (dispatchInterrupt Machine) =
    Some (None, ready s, [rd_ev mie (Z_to_bv 64 0)]);
  aligned : is_aligned_vaddr (Virtaddr base_pc) 4 = true /\
    currentlyEnabled Ext_Ziccif = Ret true /\ get_config_rvfi tt = false;
  mode : effectivePrivilege (InstructionFetch tt) status Machine = Ret Machine /\
    satp_mode Machine = Ret Bare;
  translated_pc : run mem (ready s) (translateAddr (Virtaddr base_pc) (InstructionFetch tt) Machine) =
    Some (Ok (Physaddr base_pc, PBMT_PMA, tt), ready s, translate_trace (ready s));
  protection_ok : run mem (ready s) (pmpCheck (Physaddr base_pc) 4 (InstructionFetch tt) Machine) =
    Some (None, ready s, pmp_trace (ready s));
  read_operand : run mem (ready s) (checked_mem_read (InstructionFetch tt) PBMT_PMA Machine
                    (Physaddr base_pc) 4 false false false false) =
    Some (Ok (linked_word, tt), ready s, memory_trace (ready s));
  fetch_operand : run mem (ready s) (fetch tt) =
    Some (F_Base linked_word, ready s, fetch_trace (ready s));
  actual_decode : ext_decode linked_word = Ret addi;
  zero_operand : rX (Regno 0) = Ret (Z_to_bv 64 0);
  write_guard : neq_int (@uint 5 linked_rd) 0 = true;
  write_operand : to_bits 5 (@uint 5 linked_rd) = linked_rd;
  actual_execute : run mem (register_set nextPC successor_pc (ready s)) (execute addi) =
    Some (Retire_Success tt, did_execute (ready s), [wr_ev target value]);
  actual_step : run mem (ready s) (run_hart_active 0) =
    Some (successful, did_execute (ready s), active_trace (ready s));
  pc_operand : run mem (did_execute (ready s)) (tick_pc tt) =
    Some (tt, register_set PC successor_pc (did_execute (ready s)),
      [rd_ev nextPC successor_pc; wr_ev PC successor_pc; rd_ev PC successor_pc]);
  retirement_guard : retired successful = true
}.

Lemma finish {A} mem s (v w : A) :
 v = w -> run mem s (Ret v) = Some (w, s, []).
Proof. intros ->. reflexivity. Qed.

Theorem sites_exact mem s p (H : Start mem s p) : Sites mem s p.
Proof.
  pose proof (ready_start _ _ _ H) as A.
  constructor.
  - rewrite (start_compare _ _ _ H). apply timer_due.
  - exact (update _ _ _ H).
  - rewrite (start_mip _ _ _ H). unfold rsample. rewrite register_lookup_set. destruct p; reflexivity.
  - reflexivity.
  - destruct s. do 2 take. eapply finish. apply bv_eq. reflexivity.
  - pose proof (start_filter _ _ _ H) as F. destruct H, s. do 2 take. cbn [counter_priv_filter_bit]. rewrite F. reflexivity.
  - destruct A. take. reflexivity.
  - repeat split.
  - split; reflexivity.
  - exact (translated _ _ _ A).
  - exact (pmp_off _ _ _ A).
  - exact (checked_mem _ _ _ A).
  - exact (fetched _ _ _ A).
  - exact decoded.
  - vm_compute. f_equal. apply bv_eq. reflexivity.
  - reflexivity.
  - apply bv_eq. reflexivity.
  - apply executed.
  - exact (active _ _ _ A).
  - destruct s. reflexivity.
  - reflexivity.
Qed.

(* Every generated register, including internal-only fields, is compared.
   The list omits the idempotent written_event_index := None. *)
Definition preserved s (r : register) :=
  ~ In r [R_bitvector_64 PC; R_bitvector_64 target; R_bitvector_64 mip;
          R_bitvector_64 minstret; R_bitvector_64 nextPC; R_bool minstret_increment] ->
  register_lookup r (final s) = register_lookup r s.

Lemma frame mem s p (H : Start mem s p) : forall r, preserved s r.
Proof.
  pose proof (start_event _ _ _ H) as E.
  destruct s. intros r. unfold preserved.
  destruct r as [r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r|r]; try reflexivity.
  all: destruct r; intro N; first [reflexivity | symmetry; exact E |
    exfalso; apply N; cbn [In]; repeat first [left; reflexivity | right] ].
Qed.

Record Observed (mem : ram) (s : regstate) (p : bool) : Prop := {
  site_values : Sites mem s p;
  complete : run mem s (try_step 0 false) = Some (false, final s, step_trace s p);
  exact_events : iTrace_match (try_step 0 false) (step_trace s p, inl false) /\
    pure_iTrace_aux (step_trace s p);
  other_registers : forall r, preserved s r;
  final_pc : register_lookup PC (final s) = successor_pc;
  final_priv : register_lookup cur_privilege (final s) = Machine;
  final_hart : register_lookup hart_state (final s) = HART_ACTIVE tt;
  final_mip : register_lookup mip (final s) = Z_to_bv 64 128;
  final_instret : bv_unsigned (register_lookup minstret (final s)) =
    (bv_unsigned (register_lookup minstret s) + 1) mod 18446744073709551616;
  final_next : register_lookup nextPC (final s) = successor_pc;
  final_inc : register_lookup minstret_increment (final s) = true;
  final_event : register_lookup written_event_index (final s) = None;
  final_trigger : register_lookup written_trigger_index (final s) = None;
  aliases_before : CounterAliases mem s;
  aliases_after : CounterAliases mem (final s)
}.

Theorem observed mem s p (H : Start mem s p) : Observed mem s p.
Proof.
  constructor.
  all: try exact (sites_exact _ _ _ H).
  all: try exact (step_execution _ _ _ H).
  all: try exact (run_trace _ _ _ _ _ _ (step_execution _ _ _ H)).
  all: try exact (frame _ _ _ H).
  all: try apply counter_aliases.
  all: destruct H, s; first [reflexivity | assumption].
Qed.

(* These two displays evaluate try_step directly. They accompany the
   quantified theorem and do not supply a premise to it. *)
Definition witness_run p := run witness_mem (witness_regs p) (try_step 0 false).
Definition summary (ex : execution bool) :=
  match ex with
  | Some (ret,s,_) => Some (ret, bv_unsigned (register_lookup x5 s),
                            bv_unsigned (register_lookup x6 s),
                            bv_unsigned (register_lookup PC s),
                            bv_unsigned (register_lookup minstret s))
  | None => None
  end.

Eval vm_compute in summary (witness_run false).
Eval vm_compute in summary (witness_run true).

Theorem witness_retired p :
  let s := witness_regs p in
  let t := final s in
  Observed witness_mem s p /\
  witness_run p = Some (false, t, step_trace s p) /\
  register_lookup PC t = Z_to_bv 64 0x80000004 /\
  register_lookup mcycle t = Z_to_bv 64 17 /\
  register_lookup mtime t = Z_to_bv 64 0 /\
  register_lookup mip t = Z_to_bv 64 128 /\
  bv_unsigned (register_lookup minstret t) = 0 /\
  forall i, 0 <= i < 32 ->
    value64 witness_mem t (rX (Regno i)) =
      Some (Z_to_bv 64 (if i =? bv_unsigned linked_rd then 42 else i)).
Proof.
  cbv zeta.
  split. exact (observed _ _ _ (witness_start p)).
  split. exact (step_execution _ _ _ (witness_start p)).
  do 5 (split; [reflexivity |]).
  intros i Hi. rewrite <- (Z2Nat.id i) by lia.
  generalize (Z.to_nat i) (Z2Nat.id i ltac:(lia)).
  intros j Hj. destruct j as [|j].
  { change (Some zero_reg = Some (Z_to_bv 64 0)). f_equal. apply bv_eq. reflexivity. }
  do 31 (destruct j as [|j]; [reflexivity |]).
  lia.
Qed.

(* The local machine supplies a reply and a successor register file.
   Read the addressed RAM in little-endian order. Every other request,
   including a choice, failure or exception, lacks a reply. *)
Definition permitted_reply {T} (mem : ram) (s : regstate)
    (e : outcome (fun _ => exception) T) : T -> regstate -> Prop :=
  match e in outcome _ U return U -> regstate -> Prop with
  | RegRead r _ => fun v u => v = register_lookup r s /\ u = s
  | RegWrite r _ w => fun v u => v = tt /\ u = register_set r w s
  | MemRead q => fun v u =>
      let a := bv_unsigned q.(MemReq.address) in
      let byte := fun i => bv_unsigned (mem i) in
      q = fetch_request /\
      v = inl (Z_to_bv (8 * q.(MemReq.size))
                  (byte a + 256 * (byte (a+1) + 256 * (byte (a+2) + 256 * byte (a+3)))),
               Z_to_bv q.(MemReq.num_tag) 0) /\ u = s
  | _ => fun _ _ => False
  end.

Fixpoint permitted_events mem s (es : list event) t : Prop :=
  match es with
  | [] => s = t
  | IEvent e v :: fs =>
      exists u, permitted_reply mem s e v u /\ permitted_events mem u fs t
  end.

(* Check progress and uniqueness at every reachable node, even when no
   complete trace has been supplied. Each Next consumes exactly one event.
   In particular neither an invisible Choose nor an early failure can pass. *)
Fixpoint forced_path {A} mem s (m : M A) x t (es : list event) : Prop :=
  match m with
  | Ret y => y = x /\ s = t /\ es = []
  | Next e k =>
      exists v u fs, permitted_reply mem s e v u /\ es = IEvent e v :: fs /\
      forall w z, permitted_reply mem s e w z ->
        w = v /\ z = u /\ forced_path mem z (k w) x t fs
  end.

(* A prefix may stop at any node. An infinite path would have a prefix
   longer than the exact event count. *)
Fixpoint has_prefix {A} mem s (m : M A) (n : nat) : Prop :=
  match n with
  | O => True
  | S j =>
      match m with
      | Ret _ => False
      | Next e k => exists v u, permitted_reply mem s e v u /\ has_prefix mem u (k v) j
      end
  end.

Definition Maximal {A} mem s (m : M A) x t es : Prop :=
  forced_path mem s m x t es /\
  ~ has_prefix mem s m (S (List.length es)) /\
  (iTrace_match m (es, inl x) /\ permitted_events mem s es t) /\
  forall tr u, iTrace_match m tr -> permitted_events mem s (fst tr) u ->
               tr = (es, inl x) /\ u = t.

Lemma reply_exact {T} mem s (e : outcome (fun _ => exception) T) v u :
  answer mem s e = Some (v, u) ->
  permitted_reply mem s e v u /\
  forall w z, permitted_reply mem s e w z -> w = v /\ z = u.
Proof.
  destruct e; cbn [answer permitted_reply]; try discriminate.
  - intro H. inversion H; subst. split; [split; reflexivity | auto].
  - intro H. inversion H; subst. split; [split; reflexivity | auto].
  - destruct (is_fetch mr) eqn:E; [|discriminate].
    apply is_fetch_exact in E. subst mr.
    intro H. inversion H; subst. unfold read_le32.
    match goal with
    | |- context[Z_to_bv _ (?a + 256 * (?b + 256 * (?c + 256 * ?d)))] =>
        replace (a + 256 * (b + 256 * (c + 256 * d))) with
                (a + 256 * b + 65536 * c + 16777216 * d) by ring
    end.
    split; [repeat split; reflexivity | intros w z [_ W]; exact W].
Qed.

Lemma run_forces {A} mem s (m : M A) x t es :
  run mem s m = Some (x, t, es) ->
  forced_path mem s m x t es /\ permitted_events mem s es t.
Proof.
  revert s es. induction m as [y | T e k IH]; intros s es; cbn [run forced_path].
  - intro H. inversion H; subst. repeat split.
  - destruct (answer mem s e) as [[v u]|] eqn:E; [|discriminate].
    destruct (run mem u (k v)) as [[[a b] fs]|] eqn:K; [|discriminate].
    cbn [prepend]. intro H. inversion H; subst.
    destruct (reply_exact _ _ _ _ _ E) as [R U].
    destruct (IH v u _ K) as [F P]. split.
    + exists v, u, fs. split; [exact R |]. split; [reflexivity |].
      intros w z W. destruct (U w z W) as [-> ->]. repeat split; exact F.
    + exists u. split; assumption.
Qed.

Lemma forced_bound {A} mem s (m : M A) x t es :
  forced_path mem s m x t es -> ~ has_prefix mem s m (S (List.length es)).
Proof.
  revert s es. induction m as [y | T e k IH]; intros s es F L.
  - exact L.
  - destruct F as (v & u & fs & _ & -> & all).
    destruct L as (w & z & W & L).
    exact (IH w z fs (proj2 (proj2 (all w z W))) L).
Qed.

Lemma forced_unique {A} mem s (m : M A) tr x t es u :
  iTrace_match m tr -> forced_path mem s m x t es ->
  permitted_events mem s (fst tr) u -> tr = (es, inl x) /\ u = t.
Proof.
  intro H. revert s es. induction H as
    [T e k w fs r H IH | ty k w tr H IH | y | k msg]; intros s es F P.
  - destruct F as (v & z & gs & _ & -> & all).
    destruct P as (b & W & tail). destruct (all w b W) as [-> [_ K]].
    destruct (IH b gs K tail) as [E U]. inversion E; subst. split; reflexivity.
  - destruct F as (v & z & gs & bad & _). contradiction.
  - destruct F as [-> [-> ->]]. split; [reflexivity | symmetry; exact P].
  - destruct F as (v & z & gs & bad & _). contradiction.
Qed.

Theorem run_maximal {A} mem s (m : M A) x t es :
  run mem s m = Some (x, t, es) -> Maximal mem s m x t es.
Proof.
  intro H. destruct (run_forces _ _ _ _ _ _ H) as [F P].
  split. exact F. split. exact (forced_bound _ _ _ _ _ _ F).
  split. split. exact (proj1 (run_trace _ _ _ _ _ _ H)). exact P.
  intros tr u Mtr. exact (forced_unique _ _ _ _ _ _ _ _ Mtr F).
Qed.

Theorem maximal_step mem s p (H : Start mem s p) :
  Maximal mem s (try_step 0 false) false (final s) (step_trace s p) /\
  List.length (step_trace s p) = (if p then 133 else 135)%nat.
Proof.
  split. exact (run_maximal _ _ _ _ _ _ (step_execution _ _ _ H)).
  destruct p; reflexivity.
Qed.

(* Alignment at the two checks in fetch and mag_pma_check. The
   translated address is fixed by translated, the complete read by
   checked_mem and fetched. Check the split decision in between. *)
Lemma aligned_fetch_path mem s p (H : Start mem s p) :
  let va := Virtaddr (register_lookup PC s) in
  let pa := Physaddr base_pc in
  let v := @uint 64 (bits_of_virtaddr va) in
  let a := @uint 64 (bits_of_physaddr pa) in
  v = 0x80000000 /\ a = 0x80000000 /\
  Z.rem v 4 = v mod 4 /\ v mod 4 = 0 /\
  Z.rem a 4 = a mod 4 /\ a mod 4 = 0 /\
  is_aligned_vaddr va 4 = true /\ is_aligned_paddr pa 4 = true /\
  run mem s (check_pma_with_pmp_priority (InstructionFetch tt) PBMT_PMA Machine pa 4 false) =
    Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit;
                Phys_Mem_Access_Info_granule_size_exp := 0 |}, s, [rd_ev pma_regions k03_regions]) /\
  split_misaligned pa 4 0 CannotSplit = Ret (1, 4) /\
  misaligned_order 1 = (0, 0, 1).
Proof.
  rewrite (start_pc _ _ _ H). cbv zeta. repeat split.
  destruct H. take. reflexivity.
Qed.

Lemma trigger_disabled priv payload gva :
  match_memory_trigger_before priv payload gva = Ret None.
Proof. reflexivity. Qed.

(* Extract the operand from the generated continuation at proof time.
   The disabled trigger returns the same result even for a wrong word,
   so keep the operand as data for a separate check below. *)
Definition active_with_trigger :
  { payload : MemoryTriggerPayload |
    match_memory_trigger_before Machine payload false = Ret None /\
    forall mem s p, Start mem s p ->
      run mem s (run_hart_active 0) = Some (successful, did_execute s, active_trace s) }.
Proof.
  evar (operand : MemoryTriggerPayload).
  exists operand. split. apply trigger_disabled.
  intros mem s p H.
  pose proof (loaded_word _ _ _ H) as W. pose proof (start_cfg _ _ _ H) as C.
  destruct H. unfold active_trace, prefetch_trace, execute_trace, fetch_trace,
    translate_trace, memory_trace, pmp_trace, bus_trace.
  cbn [List.app List.concat List.repeat].
  do 21 take. read_at_base C W. do 4 take.
  cbv beta iota zeta delta [returnM Defs.returnm].
  lazymatch goal with
  | |- context [match_memory_trigger_before Machine ?arg (privLevel_is_virtual Machine)] =>
      let hole := eval unfold operand in operand in unify hole arg
  end.
  rewrite trigger_disabled.
  match goal with |- context [ext_decode ?w] =>
    replace w with linked_word by (apply bv_eq; reflexivity)
  end.
  rewrite decoded.
  do 2 take.
  eapply take_write. apply bv_eq. reflexivity.
  eapply take_write. apply bv_eq. reflexivity.
  reflexivity.
Defined.

Definition fetched_trigger_payload := proj1_sig active_with_trigger.

Definition payload_fields (payload : MemoryTriggerPayload) :=
  match payload with
  | TriggerFetchInstr (@existT _ _ width (pc, inst, n)) =>
      Some (width, bv_unsigned pc, bv_unsigned inst, n)
  | _ => None
  end.

Eval vm_compute in payload_fields fetched_trigger_payload.

Lemma fetch_trigger_exact :
  payload_fields fetched_trigger_payload = Some (4, 0x80000000, bv_unsigned linked_word, 4) /\
  fetched_trigger_payload = TriggerFetchInstr (@existT _ _ 4 (base_pc, linked_word, 4)) /\
  match_memory_trigger_before Machine fetched_trigger_payload false = Ret None.
Proof.
  split. vm_compute. idtac "K03 fetch_trigger_exact payload". reflexivity.
  split. reflexivity.
  exact (proj1 (proj2_sig active_with_trigger)).
Qed.

Definition witness_x5 p :=
  match witness_run p with Some (_,s,_) => bv_unsigned (register_lookup x5 s) | None => -1 end.

(* Hold the architectural contract fixed when rd changes. Specializing the
   x5 obligation to the two inhabited inputs gives a numerical rejection. *)
Theorem first_instruction_exact :
  witness_x5 false = 42 /\ witness_x5 true = 42 /\
  forall mem s p, Start mem s p ->
    Observed mem s p /\
    register_lookup x5 (final s) = Z_to_bv 64 42 /\
    register_lookup x6 (final s) = register_lookup x6 s /\
    bv_unsigned linked_rd = 5 /\
    forall i, 0 <= i < 32 ->
      value64 mem (final s) (rX (Regno i)) =
        if i =? 5 then Some (Z_to_bv 64 42) else value64 mem s (rX (Regno i)).
Proof.
  split.
  - vm_compute.
    idtac "K03 first_instruction_exact x5 result".
    reflexivity.
  - split. vm_compute. reflexivity.
    intros mem s p H. split. exact (observed _ _ _ H).
    destruct s. do 3 (split; [reflexivity |]).
    intros i Hi. rewrite <- (Z2Nat.id i) by lia.
    generalize (Z.to_nat i) (Z2Nat.id i ltac:(lia)).
    intros j Hj. do 32 (destruct j as [|j]; [reflexivity |]). lia.
Qed.

Check first_instruction_exact.
Check maximal_step.
Check aligned_fetch_path.
Check trigger_disabled.
Check active_with_trigger.
Check fetch_trigger_exact.

Print Assumptions take_read.
Print Assumptions take_write.
Print Assumptions take_fetch.
Print Assumptions timer_due.
Print Assumptions update.
Print Assumptions pmp_off.
Print Assumptions host_outside.
Print Assumptions checked_mem.
Print Assumptions translated.
Print Assumptions fetched.
Print Assumptions decoded.
Print Assumptions executed.
Print Assumptions active.
Print Assumptions combine.
Print Assumptions combine_pair.
Print Assumptions ready_start.
Print Assumptions step_execution.
Print Assumptions finish.
Print Assumptions sites_exact.
Print Assumptions frame.
Print Assumptions observed.
Print Assumptions witness_retired.
Print Assumptions reply_exact.
Print Assumptions run_forces.
Print Assumptions forced_bound.
Print Assumptions forced_unique.
Print Assumptions run_maximal.
Print Assumptions maximal_step.
Print Assumptions aligned_fetch_path.
Print Assumptions trigger_disabled.
Print Assumptions active_with_trigger.
Print Assumptions fetch_trigger_exact.
Print Assumptions first_instruction_exact.

