From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Linked Fixture Entry.
From K06 Require Import Bytes Replies.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* K0.6. A linked User ECALL enters a linked Machine handler. Both admitted
   words at U+4 are proved here. Only the last part looks at the linked file. *)
Inductive Case := EcallCase | IllegalCase.
Definition case_word c := match c with EcallCase => 0x00000073 | IllegalCase => 0xc0001073 end.
Definition case_inst c :=
  match c with
  | EcallCase => ECALL tt
  | IllegalCase => CSRReg (Z_to_bv 12 0xc00, Regidx (Z_to_bv 5 0), Regidx (Z_to_bv 5 0), CSRRW)
  end.
Definition case_cause c (machine : bool) :=
  match c with EcallCase => if machine then 11 else 8 | IllegalCase => 2 end.
Definition case_value c := match c with EcallCase => 0 | IllegalCase => 0xc0001073 end.
Definition case_context c machine :=
  {| ExceptionContext_trap :=
       match c with EcallCase => environment_call machine | IllegalCase => E_Illegal_Instr tt end;
     ExceptionContext_excinfo_is_gva := false;
     ExceptionContext_excinfo := Z_to_bv 64 (case_value c);
     ExceptionContext_excinfo2 := None;
     ExceptionContext_excinst := None;
     ExceptionContext_excinst_offset := Z_to_bv 5 0;
     ExceptionContext_ext := None |}.

(* The machine theorems constrain only the words they fetch. The old cause
   may be any word, which covers every legal one in K0.5's list. *)
Definition CallWords c mem :=
  read_le32 mem 0x80000000 = 0x30200073 /\ read_le32 mem 0x80001000 = 0x02a00293 /\
  read_le32 mem 0x80001004 = case_word c.
Definition HandlerWord mem := read_le32 mem 0x80000004 = 0x34029073.

Definition call_pc := successor_pc.
Definition skipped_pc := Z_to_bv 64 0x80001008.
Definition handler_next := Z_to_bv 64 0x80000008.
Definition csrrw_bits := Z_to_bv 32 0x34029073.
Definition csrrw :=
  CSRReg (Z_to_bv 12 0x340, Regidx (Z_to_bv 5 5), Regidx (Z_to_bv 5 0), CSRRW).

(* The active step of call 3. Neither case retires. *)
Definition trap_result c := Step_Execute (
  match c with
  | EcallCase => Trap (User, case_context EcallCase false, call_pc)
  | IllegalCase => Illegal_Instruction tt
  end,
  {| instr_info_fetch_privilege := User;
     instr_info_fetch_trigger_reentrance := false;
     instr_info_instbits := Z_to_bv 32 (case_word c);
     instr_info_fetched_instruction := case_inst c;
     instr_info_executed_instruction := Some (case_inst c);
     instr_info_compressed := false |}).

Local Ltac same :=
  repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].

Lemma decoded_case c : ext_decode (Z_to_bv 32 (case_word c)) = Ret (case_inst c).
Proof. destruct c; vm_compute; same. Qed.
Lemma decoded_csrrw : ext_decode csrrw_bits = Ret csrrw.
Proof. vm_compute. same. Qed.

(* Trap entry updates part of an arbitrary old word. Check the three field
   operations for all words, so no saved value depends on a chosen constant. *)
Lemma concat_sum {n1 n2} (a : bv n1) (b : bv n2) n : n = (n1 + n2)%N ->
  bv_unsigned (bv_concat n a b) = bv_unsigned a * 2^Z.of_N n2 + bv_unsigned b.
Proof.
  intros ->. rewrite bv_concat_unsigned by reflexivity.
  rewrite <- Z.add_nocarry_lor, Z.shiftl_mul_pow2; [reflexivity | lia |].
  apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.ltb_spec i (Z.of_N n2)).
  - rewrite Z.shiftl_spec_low by assumption. reflexivity.
  - rewrite <- (bv_wrap_bv_unsigned n2 b), bv_wrap_spec_high by lia. apply Bool.andb_false_r.
Qed.

Local Ltac bounded w :=
  let H := fresh in pose proof (bv_unsigned_in_range _ w) as H;
  match type of H with context [bv_modulus ?n] =>
    let d := eval compute in (bv_modulus n) in change (bv_modulus n) with d in H end.
Local Ltac fields :=
  apply bv_eq;
  rewrite ?concat_sum, ?bv_zero_extend_unsigned, ?bv_extract_unsigned, ?Z_to_bv_unsigned
    by first [reflexivity | discriminate];
  rewrite ?Z.shiftr_div_pow2 by discriminate;
  unfold bv_wrap;
  repeat match goal with
  | |- context [bv_modulus ?n] => let d := eval compute in (bv_modulus n) in change (bv_modulus n) with d
  | |- context [2 ^ ?n] => let d := eval compute in (2 ^ n) in change (2 ^ n) with d
  end;
  Z.to_euclidean_division_equations; lia.

Lemma interrupt_cleared (w : bv 64) :
  update_subrange_vec_dec (n := 64) w 63 63 (Z_to_bv 1 0) = Z_to_bv 64 (bv_unsigned w mod 2^63).
Proof.
  change (update_subrange_vec_dec (n := 64) w 63 63 (Z_to_bv 1 0)) with
    (bv_concat 64 (bv_extract 64 0 w) (bv_concat 64 (Z_to_bv 1 0) (bv_extract 0 63 w))).
  assert (bv_concat 64 (Z_to_bv 1 0) (bv_extract 0 63 w) = bv_zero_extend 64 (bv_extract 0 63 w))
    as -> by (apply bv_concat_0; reflexivity).
  bounded w. fields.
Qed.

Lemma code_written (w : bv 64) (c : bv 6) :
  update_subrange_vec_dec (n := 64) (Z_to_bv 64 (bv_unsigned w mod 2^63)) 62 0
    (zero_extend' (n := 6) 63 c) = Z_to_bv 64 (bv_unsigned c).
Proof.
  set (v := Z_to_bv 64 _).
  assert (bv_unsigned v < 9223372036854775808) as V.
  { subst v. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with 18446744073709551616.
    change (2^63) with 9223372036854775808. Z.to_euclidean_division_equations; lia. }
  change (update_subrange_vec_dec (n := 64) v 62 0 (zero_extend' (n := 6) 63 c)) with
    (bv_concat 64 (bv_extract 63 1 v) (bv_concat 63 (bv_zero_extend 63 c) (bv_extract 0 0 v))).
  bounded v. bounded c. fields.
Qed.

Lemma direct_vector (tv c : bv 64) : bv_unsigned tv mod 4 = 0 -> tvec_addr tv c = Some tv.
Proof.
  intro H. unfold tvec_addr.
  change (_get_Mtvec_Mode tv) with (bv_extract 0 2 tv).
  replace (bv_extract 0 2 tv) with (Z_to_bv 2 0) by
    (apply bv_eq; rewrite bv_extract_unsigned; exact (eq_sym H)).
  change (Some (bv_concat 64 (bv_extract 2 62 tv) (Z_to_bv 2 0)) = Some tv).
  f_equal. bounded tv. fields.
Qed.

(* The status fields a trap can record or clear. Every other bit is fixed.
   An old privilege is Machine if its flag is set and otherwise User. *)
Definition status (mpie mie mpp mprv : bool) := Z_to_bv 64 (0x200000000 +
  (if mpie then 0x80 else 0) + (if mie then 0x8 else 0) +
  (if mpp then 0x1800 else 0) + (if mprv then 0x20000 else 0)).

(* Ordered writes from the exception handler, before control moves. *)
Definition save_writes c (old pc : bv 64) (machine mie mpp mprv : bool) : list update :=
  [put_reg mcause (Z_to_bv 64 (bv_unsigned old mod 2^63));
   put_reg mcause (Z_to_bv 64 (case_cause c machine));
   put_reg mstatus (status mie mie mpp mprv);
   put_reg mstatus (status mie false mpp mprv);
   put_reg mstatus (status mie false machine mprv);
   put_reg mstatus (status mie false machine mprv);
   put_reg mstatus (status mie false machine mprv);
   put_reg mtval (Z_to_bv 64 (case_value c));
   put_reg mtval2 (Z_to_bv 64 0);
   put_reg mtinst (Z_to_bv 64 0);
   put_reg mepc pc;
   put_reg cur_privilege Machine].

(* Normalise reads through earlier writes, so each value names its source. *)
Local Ltac read_from :=
  repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity];
  first [eassumption | reflexivity].
Local Ltac get := eapply performs_read; [read_from |].
Local Ltac set_to tac := eapply performs_write; [tac |].
Local Ltac put_word := set_to ltac:(first [reflexivity | apply bv_eq; reflexivity]).

(* The only premises about the old state. PC, nextPC and the old saved words
   stay free, and so does every register not named here. *)
Record Trappable s (machine mpie mie mpp mprv : bool) : Prop := {
  no_delegation : register_lookup medeleg s = Z_to_bv 64 0;
  no_guest_delegation : register_lookup hedeleg s = Z_to_bv 64 0;
  old_privilege : register_lookup cur_privilege s = destination machine;
  old_status : register_lookup mstatus s = status mpie mie mpp mprv;
  direct_mode : bv_unsigned (register_lookup mtvec s) mod 4 = 0
}.

(* The specified family of start states meets those premises. *)
Lemma saved_family v p machine mpie mie mpp mprv pc next cause value epc tv :
  bv_unsigned tv mod 4 = 0 ->
  Trappable (updated [put_reg PC pc; put_reg nextPC next; put_reg mcause cause; put_reg mtval value;
      put_reg mepc epc; put_reg mtvec tv; put_reg cur_privilege (destination machine);
      put_reg mstatus (status mpie mie mpp mprv)] (profile_regs false v p))
    machine mpie mie mpp mprv.
Proof. intro V. constructor; [reflexivity .. | exact V]. Qed.

Lemma handler_saves c machine mpie mie mpp mprv mem s pc :
  Trappable s machine mpie mie mpp mprv ->
  Performs mem s (exception_handler (destination machine) (case_context c machine) pc)
    (register_lookup mtvec s)
    (save_writes c (register_lookup mcause s) pc machine mie mpp mprv) []
    (if machine then 32 else 31).
Proof.
  intros [D G P S V]. unfold save_writes.
  destruct c, machine; (do 4 get; try get; set_to ltac:(apply interrupt_cleared); get;
    set_to ltac:(etransitivity; [apply code_written | apply bv_eq; reflexivity]); do 2 get;
    set_to ltac:(destruct mpie, mie, mpp, mprv; apply bv_eq; reflexivity); get;
    set_to ltac:(destruct mie, mpp, mprv; apply bv_eq; reflexivity); do 2 get;
    set_to ltac:(destruct mie, mpp, mprv; apply bv_eq; reflexivity); do 2 get;
    set_to ltac:(destruct mie, mprv; apply bv_eq; reflexivity); get;
    set_to ltac:(destruct mie, mprv; apply bv_eq; reflexivity); do 5 put_word; do 6 get;
    rewrite (direct_vector _ _ V); apply performs_done; reflexivity).
Qed.

(* The ECALL reads its own PC. The handler saves the value it is given.
   Neither uses nextPC, so the following address cannot be the source. *)
Theorem saved_values machine mpie mie mpp mprv mem s :
  Trappable s machine mpie mie mpp mprv ->
  let pc := register_lookup PC s in
  let context := case_context EcallCase machine in
  Performs mem s (execute_ECALL tt) (Trap (destination machine, context, pc)) [] [] 3 /\
  Performs mem s (exception_handler (destination machine) context pc)
    (register_lookup mtvec s)
    (save_writes EcallCase (register_lookup mcause s) pc machine mie mpp mprv) []
    (if machine then 32 else 31).
Proof.
  intros T pc context. split; [|apply (handler_saves _ _ mpie); exact T].
  destruct T as [_ _ P _ _]. do 3 get. apply performs_done.
  unfold context, case_context. destruct machine; same.
Qed.

(* The states at the four calls. K0.5 supplies the first two transitions. *)
Definition after_two s := second (first false s).
Definition entry_writes c (old : bv 64) : list update :=
  [put_reg mip (Z_to_bv 64 0x80);
   put_reg minstret_increment true;
   put_reg nextPC (Z_to_bv 64 0x80001008);
   put_reg mcause (Z_to_bv 64 (bv_unsigned old mod 2^63));
   put_reg mcause (Z_to_bv 64 (case_cause c false));
   put_reg mstatus (Z_to_bv 64 0x200000000);
   put_reg mstatus (Z_to_bv 64 0x200000000);
   put_reg mstatus (Z_to_bv 64 0x200000000);
   put_reg mstatus (Z_to_bv 64 0x200000000);
   put_reg mstatus (Z_to_bv 64 0x200000000);
   put_reg mtval (Z_to_bv 64 (case_value c));
   put_reg mtval2 (Z_to_bv 64 0);
   put_reg mtinst (Z_to_bv 64 0);
   put_reg mepc (Z_to_bv 64 0x80001004);
   put_reg cur_privilege Machine;
   put_reg nextPC (Z_to_bv 64 0x80000004);
   put_reg PC (Z_to_bv 64 0x80000004);
   put_reg written_event_index None].
Definition at_entry c s := updated (entry_writes c (register_lookup mcause s)) (after_two s).
Definition start_writes (count : bv 64) : list update :=
  [put_reg mip (Z_to_bv 64 0x80);
   put_reg minstret_increment true;
   put_reg nextPC (Z_to_bv 64 0x80000008);
   put_reg mscratch (Z_to_bv 64 42);
   put_reg PC (Z_to_bv 64 0x80000008);
   put_reg minstret (successor count);
   put_reg written_event_index None].
Definition at_start c s :=
  updated (start_writes (register_lookup minstret (at_entry c s))) (at_entry c s).

(* Everything try_step does after its active step, taken from the generated
   definition. The lemma below checks that nothing lies in between. *)
Definition after_active : Step -> M bool :=
  ltac:(let body := eval cbv beta delta [try_step Defs.bind0] in (try_step 0 false) in
        match body with
        | context [Defs.bind (match _ with HART_WAITING _ => _ | HART_ACTIVE _ => _ end) ?k] => exact k
        end).

Record Steppable s priv : Prop := {
  no_deadline : register_lookup mtimecmp s = Z_to_bv 64 0;
  no_software : register_lookup msip s = Z_to_bv 32 0;
  timer_pending : register_lookup mip s = pending_word true;
  step_privilege : register_lookup cur_privilege s = priv;
  counting : register_lookup mcountinhibit s = Z_to_bv 32 0;
  unfiltered : register_lookup minstretcfg s = Z_to_bv 64 0;
  hart_ready : register_lookup hart_state s = HART_ACTIVE tt
}.

Lemma prefix_read {A} mem s r v (k : type_of_register r -> M A) es t rest :
  register_lookup r s = v -> Prefix mem s (k v) es t rest ->
  Prefix mem s (Next (RegRead r None) k) (rd_ev r v :: es) t rest.
Proof. intros <- P. eapply prefix_next; [reflexivity | exact P]. Qed.

Lemma prefix_write {A} mem s r v w (k : unit -> M A) es t rest :
  w = v -> Prefix mem (register_set r v s) (k tt) es t rest ->
  Prefix mem s (Next (RegWrite r None w) k) (wr_ev r v :: es) t rest.
Proof. intros -> P. eapply prefix_next; [reflexivity | exact P]. Qed.

Lemma before_active mem s index machine :
  Steppable s (destination machine) ->
  Prefix mem s (try_step index false) (sample_trace s true ++ count_trace s) (ready s)
    (Defs.bind (run_hart_active index) after_active).
Proof.
  intros [D W T P C F H].
  refine (prefix_pair (sampled mem s true D W T) _ _ _ _ _ _).
  unfold count_trace, at_reg, ready, rsample. rewrite P, F.
  do 3 (eapply prefix_read; [read_from |]).
  eapply prefix_write; [destruct machine; reflexivity |].
  eapply prefix_read; [read_from |]. apply prefix_here.
Qed.

(* The active step is an exact cut of the whole call. Its result, and not
   the Boolean returned by the call, decides retirement. The prefix touches
   registers only, where K0.5's responder and this one agree. *)
Definition Cut mem s index result active_writes last_writes j : Prop :=
  Prefix mem s (try_step index false) (sample_trace s true ++ count_trace s) (ready s)
    (Defs.bind (run_hart_active index) after_active) /\
  Performs mem (updated active_writes (ready s)) (after_active result) false last_writes [] j.

Lemma cut_performs mem s index result ws bs i vs j :
  Performs mem (ready s) (run_hart_active index) result ws bs i ->
  Cut mem s index result ws vs j ->
  Performs mem s (try_step index false) false
    (put_reg mip (pending_word true) :: put_reg minstret_increment true :: ws ++ vs)
    bs (12 + (i + j)).
Proof.
  intros R [P K].
  pose proof (performs_after _ _ _ _ _ _ _ _ _ _ P (performs_bind _ _ _ _ _ _ _ _ _ _ _ _ R K)) as H.
  rewrite List.app_nil_r in H. exact H.
Qed.

Definition active_count c := (match c with EcallCase => 37 | IllegalCase => 35 end)%nat.
Local Ltac step := eapply performs_read; [reflexivity |].
Local Ltac fetch_at a W := eapply (performs_fetch _ _ a); [repeat split; discriminate | exact W |].
Local Ltac decode_as word lemma :=
  match goal with |- context [ext_decode ?w] =>
    replace w with word by (apply bv_eq; reflexivity)
  end; rewrite lemma.

Lemma active_trap c mem v p :
  read_le32 mem 0x80001004 = case_word c ->
  Performs mem (ready (after_two (profile_regs false v p))) (run_hart_active 2) (trap_result c)
    [put_reg nextPC skipped_pc] [bus_event 0x80001004 (Z_to_bv 32 (case_word c))] (active_count c).
Proof.
  intro W. destruct c; do 26 step; fetch_at 0x80001004 W; do 4 step.
  - decode_as (Z_to_bv 32 (case_word EcallCase)) (decoded_case EcallCase).
    do 2 step. put_word. do 3 step. apply performs_done. unfold trap_result, case_context. same.
  - decode_as (Z_to_bv 32 (case_word IllegalCase)) (decoded_case IllegalCase).
    do 2 step. put_word. step. apply performs_done. unfold trap_result. same.
Qed.

(* What try_step does with that active result. An illegal instruction takes
   its PC and privilege from the registers rather than from the result. *)
Definition delivery c :=
  match c with
  | EcallCase => Defs.bind (exception_handler User (case_context EcallCase false) call_pc) set_next_pc
  | IllegalCase => handle_exception (case_context IllegalCase false)
  end.
Definition delivery_count c := (match c with EcallCase => 32 | IllegalCase => 34 end)%nat.

Lemma delivered c mem v p :
  let s := updated [put_reg nextPC skipped_pc] (ready (after_two (profile_regs false v p))) in
  Performs mem s (delivery c) tt
    (save_writes c (old_cause v) call_pc false false false false ++ [put_reg nextPC trap_pc]) []
    (delivery_count c).
Proof.
  intro s. assert (Trappable s false true false false false) as T by (constructor; reflexivity).
  pose proof (handler_saves c _ _ _ _ _ mem s call_pc T) as H.
  destruct c; [| do 2 step].
  all: refine (performs_bind _ _ _ _ _ _ _ _ _ _ _ _ H _); put_word; apply performs_done; reflexivity.
Qed.

Lemma cut_trap c mem v p :
  let s := after_two (profile_regs false v p) in
  Cut mem s 2 (trap_result c) [put_reg nextPC skipped_pc]
    ((save_writes c (old_cause v) call_pc false false false false ++ [put_reg nextPC trap_pc]) ++
     [put_reg PC trap_pc; put_reg written_event_index None])
    (delivery_count c + 6).
Proof.
  intro s. split; [apply (before_active _ _ _ false); constructor; reflexivity |].
  assert (case_context IllegalCase false = make_instr_exception_context (E_Illegal_Instr tt)
    (zero_extend' (n := 32) 64 (Z_to_bv 32 (case_word IllegalCase)))) as X
    by (unfold case_context, make_instr_exception_context; same).
  pose proof (delivered c mem v p) as D. unfold delivery in D. destruct c; [| rewrite X in D].
  all: refine (performs_nested _ _ _ _ _ _ _ _ _ _ _ _ _ D _);
    do 2 step; put_word; step; put_word; step; apply performs_done; reflexivity.
Qed.

Lemma call_trap c mem v p :
  read_le32 mem 0x80001004 = case_word c ->
  Performs mem (after_two (profile_regs false v p)) (try_step 2 false) false
    (entry_writes c (old_cause v)) [bus_event 0x80001004 (Z_to_bv 32 (case_word c))] 87.
Proof.
  intro W. pose proof (cut_performs _ _ _ _ _ _ _ _ _ (active_trap c mem v p W) (cut_trap c mem v p)) as H.
  destruct c; exact H.
Qed.

Lemma active_csrrw c mem v p :
  HandlerWord mem ->
  Performs mem (ready (at_entry c (profile_regs false v p))) (run_hart_active 3)
    (successful Machine true csrrw_bits csrrw)
    [put_reg nextPC handler_next; put_reg mscratch result_x5] [bus_event 0x80000004 csrrw_bits] 115.
Proof.
  intro W. do 102 step. fetch_at 0x80000004 W. do 4 step. decode_as csrrw_bits decoded_csrrw.
  do 2 step. put_word. do 3 step. put_word. step. apply performs_done. unfold successful. same.
Qed.

Lemma retires mem s priv reentrant bits inst pc count :
  register_lookup hart_state s = HART_ACTIVE tt ->
  register_lookup minstret_increment s = true ->
  register_lookup written_trigger_index s = None ->
  register_lookup nextPC s = pc -> register_lookup minstret s = count ->
  Performs mem s (after_active (successful priv reentrant bits inst)) false
    [put_reg PC pc; put_reg minstret (successor count); put_reg written_event_index None] [] 10.
Proof.
  intros H I W N C. do 3 get. put_word. do 3 get. put_word. put_word. get.
  apply performs_done. reflexivity.
Qed.

Lemma cut_csrrw c mem v p :
  let e := at_entry c (profile_regs false v p) in
  Cut mem e 3 (successful Machine true csrrw_bits csrrw)
    [put_reg nextPC handler_next; put_reg mscratch result_x5]
    [put_reg PC handler_next; put_reg minstret (successor (register_lookup minstret e));
     put_reg written_event_index None] 10.
Proof.
  intro e. split; [apply (before_active _ _ _ true); constructor; reflexivity |].
  (* Rewrite here. Unification would compare the two states first. *)
  apply retires; [reflexivity .. |].
  unfold updated, ready, rsample; cbn [List.fold_left projT1 projT2 put_reg]. read_from.
Qed.

Lemma call_csrrw c mem v p :
  HandlerWord mem ->
  let e := at_entry c (profile_regs false v p) in
  Performs mem e (try_step 3 false) false (start_writes (register_lookup minstret e))
    [bus_event 0x80000004 csrrw_bits] 137.
Proof.
  intros W e.
  exact (cut_performs _ _ _ _ _ _ _ _ _ (active_csrrw c mem v p W) (cut_csrrw c mem v p)).
Qed.

(* Separate read-only queries at the two fetches, as in K0.5's FetchSites.
   They add no step. The reads they make are part of the full trace. *)
Definition Query {A} mem s (m : M A) x bs : Prop := exists n, Performs mem s m x [] bs n.
Definition pmp_match s i pc :=
  let addr := fun j => vec_access_dec (register_lookup pmpaddr_n s) j in
  pmpMatchAddr (Physaddr pc) (Z_to_bv 64 4) (vec_access_dec (register_lookup pmpcfg_n s) i)
    (addr i) (if i =? 0 then Z_to_bv 64 0 else addr (i-1)).
Record SiteFacts mem s a priv bits : Prop := {
  site_state : register_lookup PC s = Z_to_bv 64 a /\ register_lookup cur_privilege s = priv;
  site_mode : effectivePrivilege (InstructionFetch tt) (register_lookup mstatus s) priv = Ret priv /\
    satp_mode priv = Ret Bare;
  site_aligned : is_aligned_vaddr (Virtaddr (Z_to_bv 64 a)) 4 = true /\
    is_aligned_paddr (Physaddr (Z_to_bv 64 a)) 4 = true /\ currentlyEnabled Ext_Ziccif = Ret true;
  site_translated : Query mem s (translateAddr (Virtaddr (Z_to_bv 64 a)) (InstructionFetch tt) priv)
    (Ok (Physaddr (Z_to_bv 64 a), PBMT_PMA, tt)) [];
  site_protected : Query mem s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) priv) None [];
  site_memory : Query mem s
    (check_pma_with_pmp_priority (InstructionFetch tt) PBMT_PMA priv (Physaddr (Z_to_bv 64 a)) 4 false)
    (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit;
           Phys_Mem_Access_Info_granule_size_exp := 0 |}) [];
  site_unsplit : split_misaligned (Physaddr (Z_to_bv 64 a)) 4 0 CannotSplit = Ret (1, 4) /\
    misaligned_order 1 = (0, 0, 1);
  site_read : Query mem s (checked_mem_read (InstructionFetch tt) PBMT_PMA priv
    (Physaddr (Z_to_bv 64 a)) 4 false false false false) (Ok (bits, tt)) [bus_event a bits];
  site_fetched : Query mem s (fetch tt) (F_Base bits) [bus_event a bits]
}.

Lemma site_call c mem v p :
  read_le32 mem 0x80001004 = case_word c ->
  let s := ready (after_two (profile_regs false v p)) in
  SiteFacts mem s 0x80001004 User (Z_to_bv 32 (case_word c)) /\
  pmp_match s 0 call_pc = Ret PMP_Match /\
  pmpCheckRWX (vec_access_dec (register_lookup pmpcfg_n s) 0) (InstructionFetch tt) = Ret true.
Proof.
  intros W s. split; [|split; apply napot].
  constructor; try (repeat split; reflexivity); eexists.
  - do 4 step. apply performs_done; same.
  - do 3 step. apply performs_done; same.
  - step. apply performs_done; same.
  - do 6 step. fetch_at 0x80001004 W. apply performs_done. destruct c; same.
  - do 19 step. fetch_at 0x80001004 W. destruct c; apply performs_done; same.
Qed.

Lemma site_vector c mem v p :
  HandlerWord mem ->
  let s := ready (at_entry c (profile_regs false v p)) in
  SiteFacts mem s 0x80000004 Machine csrrw_bits /\
  forall i, 0 <= i < 16 -> pmp_match s i trap_pc = Ret PMP_NoMatch.
Proof.
  intros W s. split.
  - constructor; try (repeat split; reflexivity); eexists.
    + do 4 step. apply performs_done; same.
    + do 78 step. apply performs_done; same.
    + step. apply performs_done; same.
    + do 81 step. fetch_at 0x80000004 W. apply performs_done. same.
    + do 94 step. fetch_at 0x80000004 W. apply performs_done. same.
  - intros i Hi. rewrite <- (Z2Nat.id i) by lia.
    generalize (Z.to_nat i) (Z2Nat.id i ltac:(lia)). intros j Hj.
    do 16 (destruct j as [|j]; [reflexivity |]). lia.
Qed.

(* MTIP is pending and every individual enable is clear. In User the clear
   MIE bit would mask nothing, so this holds for each privilege. *)
Definition Quiet mem s := register_lookup mip s = pending_word true /\
  Performs mem s (dispatchInterrupt (register_lookup cur_privilege s)) None [] [] 1.
Lemma quiet mem s : register_lookup mip s = pending_word true ->
  register_lookup mie s = Z_to_bv 64 0 -> Quiet mem s.
Proof. intros P E. split; [exact P |]. get. apply performs_done. reflexivity. Qed.

(* A register outside the write list keeps its value. Compute this from the
   list. Comparing the two states register by register does not finish. *)
Lemma updated_elsewhere ws s r :
  ~ In r (map (@projT1 _ _) ws) -> register_lookup r (updated ws s) = register_lookup r s.
Proof.
  revert s. induction ws as [|[r' v] ws IH]; intros s N; [reflexivity |].
  cbn [updated List.fold_left projT1 projT2]. etransitivity; [apply IH; intro I; apply N; right; exact I |].
  apply irrelevant_register_set. apply Bool.not_true_iff_false. intro E. apply N. left. cbn [projT1].
  destruct r, r'; cbn [register_beq] in E; try discriminate; autorewrite with register_beq_iffs in E;
    subst; reflexivity.
Qed.

Lemma updated_frame ws s changed same_value :
  (forall r, In r (map (@projT1 _ _) ws) -> In r (changed ++ same_value)) ->
  (forall r, In r same_value -> register_lookup r (updated ws s) = register_lookup r s) ->
  frame s (updated ws s) changed.
Proof.
  intros A S r N. destruct (in_dec Decidable_eq_register r same_value) as [I | O]; [exact (S r I) |].
  apply updated_elsewhere. intro W. apply A, List.in_app_or in W. tauto.
Qed.

(* Only these registers may differ. All integer registers are preserved. *)
Definition entry_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_Privilege cur_privilege; R_bitvector_64 mcause;
   R_bitvector_64 mepc; R_bitvector_64 mtval; R_bitvector_64 mstatus].
Definition start_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_bitvector_64 mscratch; R_bitvector_64 minstret].

Lemma trap_frames c v p :
  let s := profile_regs false v p in let e := at_entry c s in
  frame (after_two s) e entry_changes /\ frame e (at_start c s) start_changes.
Proof.
  intros s e. split.
  - apply (updated_frame _ _ _ [R_bitvector_64 mip; R_bool minstret_increment; R_bitvector_64 mtval2;
      R_bitvector_64 mtinst; R_k03_pair_written_event_index written_event_index]).
    + intros r I. cbn in I |- *. tauto.
    + intros r I. cbn [In] in I. destruct I as [<-|[<-|[<-|[<-|[<-|[]]]]]].
      * exact (eq_refl (pending_word true)).
      * exact (eq_refl true).
      * exact (eq_refl (Z_to_bv 64 0)).
      * exact (eq_refl (Z_to_bv 64 0)).
      * exact (eq_refl None).
  - apply (updated_frame _ _ _ [R_bitvector_64 mip; R_bool minstret_increment;
      R_k03_pair_written_event_index written_event_index]).
    + intros r I. cbn in I |- *. tauto.
    + intros r I. cbn [In] in I. destruct I as [<-|[<-|[<-|[]]]].
      * exact (eq_refl (pending_word true)).
      * exact (eq_refl true).
      * exact (eq_refl None).
Qed.

(* K0.5 proved its two calls over its own image. That image and this RAM
   agree on the only two words those calls read. *)
Lemma carried {A} c mem s (m : M A) r :
  CallWords c mem -> run witness_mem s m = Some r -> exec mem s m = Some r.
Proof. intros (B & U & _). apply carry; [rewrite B | rewrite U]; vm_compute; reflexivity. Qed.

(* Sequence the actual calls, starting with K0.5's pair. *)
Definition and_then {A} (m : M A) index : M (A * bool) :=
  Defs.bind m (fun r => Defs.bind (try_step index false) (fun b => returnM (r, b))).
Definition three_calls := and_then pair_program 2.
Definition four_calls := and_then three_calls 3.

Lemma and_then_performs {A} mem s (m : M A) t index x ws bs n y vs cs j :
  Performs mem s m x ws bs n -> updated ws s = t ->
  Performs mem t (try_step index false) y vs cs j ->
  Performs mem s (and_then m index) (x, y) (ws ++ vs) (bs ++ cs) (n + j).
Proof.
  intros P T Q. rewrite <- T in Q. apply (performs_bind _ _ _ _ _ _ _ _ _ _ _ _ P).
  rewrite <- (List.app_nil_r vs), <- (List.app_nil_r cs), <- (Nat.add_0_r j).
  apply (performs_bind _ _ _ _ _ _ _ _ _ _ _ _ Q). apply performs_done. reflexivity.
Qed.

Definition count_plus (w : bv 64) k := (bv_unsigned w + k) mod 18446744073709551616.
Lemma counted w :
  bv_unsigned (successor (successor w)) = count_plus w 2 /\
  bv_unsigned (successor (successor (successor w))) = count_plus w 3.
Proof.
  unfold successor, count_plus. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 64) with 18446744073709551616.
  rewrite !Zplus_mod_idemp_l, <- !Z.add_assoc. split; reflexivity.
Qed.

(* The trap state at E, against the initial state s. *)
Record SavedState c s e : Prop := {
  entered : register_lookup PC e = trap_pc /\ register_lookup nextPC e = trap_pc /\
    register_lookup cur_privilege e = Machine /\ register_lookup hart_state e = HART_ACTIVE tt;
  saved_cause : bv_unsigned (register_lookup mcause e) = case_cause c false;
  saved_pc : register_lookup mepc e = call_pc;
  saved_value : bv_unsigned (register_lookup mtval e) = case_value c;
  saved_status : bv_unsigned (register_lookup mstatus e) = 0x200000000 /\
    _get_Mstatus_MPP (register_lookup mstatus e) = privLevel_to_bits User;
  unused_saves : register_lookup mtval2 e = Z_to_bv 64 0 /\ register_lookup mtinst e = Z_to_bv 64 0;
  not_counted : bv_unsigned (register_lookup minstret e) = count_plus (register_lookup minstret s) 2 /\
    register_lookup minstret_increment e = true
}.

Definition first_two_writes s p :=
  writes (first_trace false s p) ++ writes (second_trace false (first false s)).

(* Results 1 to 3, ending at E = at_entry c s. *)
Record TrapEntry c mem s p : Prop := {
  mret_call : exec mem s (try_step 0 false) = Some (false, first false s, first_trace false s p);
  mret_retires : exec mem (ready s) (run_hart_active 0) =
    Some (successful Machine true mret_bits (MRET tt), first_active false s,
          first_active_trace false (ready s));
  addi_call : let t := first false s in
    exec mem t (try_step 1 false) = Some (false, after_two s, second_trace false t);
  addi_retires : let t := first false s in
    exec mem (ready t) (run_hart_active 1) =
      Some (successful User false addi_bits addi, second_active t, second_active_trace false (ready t));
  user_boundaries : let t := first false s in
    Boundary mem s t false user_pc /\ Boundary mem t (after_two s) false successor_pc /\
    register_lookup x5 (after_two s) = result_x5;
  call_site : let r := ready (after_two s) in
    SiteFacts mem r 0x80001004 User (Z_to_bv 32 (case_word c)) /\
    pmp_match r 0 call_pc = Ret PMP_Match /\
    pmpCheckRWX (vec_access_dec (register_lookup pmpcfg_n r) 0) (InstructionFetch tt) = Ret true;
  call_traps : Performs mem (ready (after_two s)) (run_hart_active 2) (trap_result c)
    [put_reg nextPC skipped_pc] [bus_event 0x80001004 (Z_to_bv 32 (case_word c))] (active_count c);
  call_cut : Cut mem (after_two s) 2 (trap_result c) [put_reg nextPC skipped_pc]
    ((save_writes c (register_lookup mcause s) call_pc false false false false ++
      [put_reg nextPC trap_pc]) ++ [put_reg PC trap_pc; put_reg written_event_index None])
    (delivery_count c + 6);
  call_enters : Finished mem (after_two s) (try_step 2 false) false (at_entry c s)
    (entry_writes c (register_lookup mcause s)) [bus_event 0x80001004 (Z_to_bv 32 (case_word c))] 87;
  call_quiet : Quiet mem (ready (after_two s)) /\ Quiet mem (at_entry c s);
  call_saved : SavedState c s (at_entry c s);
  call_frame : frame (after_two s) (at_entry c s) entry_changes;
  three_finish : Finished mem s three_calls (false, false, false) (at_entry c s)
    (first_two_writes s p ++ entry_writes c (register_lookup mcause s))
    [bus_event 0x80000000 mret_bits; bus_event 0x80001000 addi_bits;
     bus_event 0x80001004 (Z_to_bv 32 (case_word c))]
    (if p then 300 else 302)
}.

Lemma pair_performs c mem v p :
  CallWords c mem -> let s := profile_regs false v p in
  Performs mem s pair_program (false, false) (first_two_writes s p)
    [bus_event 0x80000000 mret_bits; bus_event 0x80001000 addi_bits] (if p then 213 else 215) /\
  updated (first_two_writes s p) s = after_two s.
Proof.
  intros W s.
  assert (exec mem s pair_program = Some (false, false, after_two s,
    first_trace false s p ++ second_trace false (first false s))) as E.
  { apply (carried c _ _ _ _ W). unfold pair_program, Defs.bind, witness_mem.
    rewrite run_bind, (execute_first _ false v p), run_bind, (execute_second _ false v p), returned,
      List.app_nil_r. reflexivity. }
  apply exec_performs in E as [T P]. unfold first_two_writes. rewrite <- writes_app.
  split; [destruct p; exact P | symmetry; exact T].
Qed.

Theorem through_entry c v p mem :
  CallWords c mem -> TrapEntry c mem (profile_regs false v p) p.
Proof.
  intro W. pose proof W as (_ & _ & E). constructor.
  - exact (carried c _ _ _ _ W (execute_first _ false v p)).
  - exact (carried c _ _ _ _ W (active_first _ false v p)).
  - exact (carried c _ _ _ _ W (execute_second _ false v p)).
  - exact (carried c _ _ _ _ W (active_second _ false v p)).
  - destruct (boundaries mem false v p) as [F S]. split; [exact F | split; [exact S | reflexivity]].
  - exact (site_call c mem v p E).
  - exact (active_trap c mem v p E).
  - exact (cut_trap c mem v p).
  - exact (performs_finished _ _ _ _ _ _ _ (call_trap c mem v p E)).
  - split; apply quiet; reflexivity.
  - constructor; [repeat split; reflexivity | destruct c; reflexivity | reflexivity |
      destruct c; reflexivity | split; [reflexivity | apply bv_eq; reflexivity] |
      split; reflexivity | split; [|reflexivity]].
    change (register_lookup minstret (at_entry c (profile_regs false v p))) with
      (successor (successor (old_instret v))).
    change (register_lookup minstret (profile_regs false v p)) with (old_instret v).
    apply counted.
  - exact (proj1 (trap_frames c v p)).
  - destruct (pair_performs c mem v p W) as [P T].
    pose proof (performs_finished _ _ _ _ _ _ _
      (and_then_performs _ _ _ _ _ _ _ _ _ _ _ _ _ P T (call_trap c mem v p E))) as F.
    rewrite updated_app, T in F. destruct p; exact F.
Qed.

(* Result 4, ending at H = at_start c s. *)
Record HandlerStart c mem s p : Prop := {
  vector_site : let r := ready (at_entry c s) in
    SiteFacts mem r 0x80000004 Machine csrrw_bits /\
    forall i, 0 <= i < 16 -> pmp_match r i trap_pc = Ret PMP_NoMatch;
  csrrw_retires : Performs mem (ready (at_entry c s)) (run_hart_active 3)
    (successful Machine true csrrw_bits csrrw)
    [put_reg nextPC handler_next; put_reg mscratch result_x5] [bus_event 0x80000004 csrrw_bits] 115;
  csrrw_cut : Cut mem (at_entry c s) 3 (successful Machine true csrrw_bits csrrw)
    [put_reg nextPC handler_next; put_reg mscratch result_x5]
    [put_reg PC handler_next; put_reg minstret (successor (register_lookup minstret (at_entry c s)));
     put_reg written_event_index None] 10;
  csrrw_call : Finished mem (at_entry c s) (try_step 3 false) false (at_start c s)
    (start_writes (register_lookup minstret (at_entry c s))) [bus_event 0x80000004 csrrw_bits] 137;
  start_quiet : Quiet mem (ready (at_entry c s)) /\ Quiet mem (at_start c s);
  start_values : let h := at_start c s in
    register_lookup PC h = handler_next /\ register_lookup nextPC h = handler_next /\
    register_lookup cur_privilege h = Machine /\
    bv_unsigned (register_lookup mscratch h) = 42 /\
    bv_unsigned (register_lookup minstret h) = count_plus (register_lookup minstret s) 3;
  start_frame : frame (at_entry c s) (at_start c s) start_changes;
  four_finish : Finished mem s four_calls (false, false, false, false) (at_start c s)
    ((first_two_writes s p ++ entry_writes c (register_lookup mcause s)) ++
     start_writes (register_lookup minstret (at_entry c s)))
    [bus_event 0x80000000 mret_bits; bus_event 0x80001000 addi_bits;
     bus_event 0x80001004 (Z_to_bv 32 (case_word c)); bus_event 0x80000004 csrrw_bits]
    (if p then 437 else 439)
}.

Theorem through_handler c v p mem :
  CallWords c mem -> HandlerWord mem -> HandlerStart c mem (profile_regs false v p) p.
Proof.
  intros W H. constructor.
  - exact (site_vector c mem v p H).
  - exact (active_csrrw c mem v p H).
  - exact (cut_csrrw c mem v p).
  - exact (performs_finished _ _ _ _ _ _ _ (call_csrrw c mem v p H)).
  - split; apply quiet; reflexivity.
  - split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    change (register_lookup minstret (at_start c (profile_regs false v p))) with
      (successor (successor (successor (old_instret v)))).
    change (register_lookup minstret (profile_regs false v p)) with (old_instret v).
    apply counted.
  - exact (proj2 (trap_frames c v p)).
  - destruct (three_finish _ _ _ _ (through_entry c v p mem W)) as (es & E & _ & R & B & N).
    destruct (exec_performs _ _ _ _ _ _ E) as [T P]. rewrite R, B, N in P. rewrite R in T.
    pose proof (performs_finished _ _ _ _ _ _ _
      (and_then_performs _ _ _ _ _ _ _ _ _ _ _ _ _ P (eq_sym T) (call_csrrw c mem v p H))) as F.
    rewrite updated_app, <- T in F. destruct p; exact F.
Qed.

(* Only the definitions below look at the linked file: 16 bytes from its two
   loads, then the zero-filled rest of the User page. *)
Definition linked_at (a : Z) : option (bv 8) :=
  if (0x80000000 <=? a) && (a <? 0x80000008) then
    nth_error [byte0; byte1; byte2; byte3; byte4; byte5; byte6; byte7] (Z.to_nat (a - 0x80000000))
  else if (0x80001000 <=? a) && (a <? 0x80001008) then
    nth_error [byte8; byte9; byte10; byte11; byte12; byte13; byte14; byte15] (Z.to_nat (a - 0x80001000))
  else if (0x80001008 <=? a) && (a <? 0x80002000) then Some (Z_to_bv 8 0)
  else None.
Definition Placed (mem : ram) : Prop := forall a b, linked_at a = Some b -> mem a = b.
Definition placed_over (other : ram) : ram :=
  fun a => match linked_at a with Some b => b | None => other a end.
Definition linked_ram := placed_over (fun _ => Z_to_bv 8 0).

(* The bytes select the case. Any third word leaves it undefined. *)
Definition linked_word := read_le32 linked_ram 0x80001004.
Definition linked_case : option Case :=
  if linked_word =? case_word EcallCase then Some EcallCase else
  if linked_word =? case_word IllegalCase then Some IllegalCase else None.

Lemma layout :
  bv_unsigned trap_pc = bv_unsigned base_pc + 4 /\ bv_unsigned user_pc = bv_unsigned base_pc + 4096 /\
  bv_unsigned call_pc = bv_unsigned user_pc + 4 /\
  bv_unsigned base_pc mod 4096 = 0 /\ bv_unsigned user_pc mod 4096 = 0 /\
  bv_unsigned trap_pc mod 4 = 0 /\ bv_unsigned call_pc mod 4 = 0 /\
  0x80000000 <= bv_unsigned base_pc /\ bv_unsigned user_pc + 4096 <= 0x87e00000 /\ 0x87e00000 < 2^56 /\
  (forall a, 0x80001008 <= a < 0x80002000 -> linked_at a = Some (Z_to_bv 8 0)) /\
  (forall a, a < 0x80000000 \/ 0x80000008 <= a < 0x80001000 \/ 0x80002000 <= a -> linked_at a = None) /\
  (forall other, Placed (placed_over other) /\
    forall a, linked_at a = None -> placed_over other a = other a).
Proof.
  do 10 (split; [first [reflexivity | discriminate] |]).
  split; [|split; [|intro other; split]].
  1, 2: intros a R; unfold linked_at;
    repeat match goal with |- context [(?l <=? a) && (a <? ?u)] =>
      destruct (Z.leb_spec l a), (Z.ltb_spec a u); cbn [andb]; try lia end; reflexivity.
  - intros a b E. unfold placed_over. rewrite E. reflexivity.
  - intros a E. unfold placed_over. rewrite E. reflexivity.
Qed.

Lemma placed_word mem a : Placed mem ->
  (forall i, In i [0; 1; 2; 3] -> linked_at (a + i) <> None) ->
  read_le32 mem a = read_le32 linked_ram a.
Proof.
  intros P I.
  assert (forall i, In i [0; 1; 2; 3] -> mem (a + i) = linked_ram (a + i)) as E.
  { intros i J. specialize (I i J). unfold linked_ram, placed_over.
    destruct (linked_at (a + i)) as [b|] eqn:L; [exact (P _ _ L) | contradiction]. }
  pose proof (E 0 ltac:(cbn; tauto)) as E0. rewrite Z.add_0_r in E0.
  unfold read_le32. rewrite E0, (E 1), (E 2), (E 3) by (cbn; tauto). reflexivity.
Qed.

Lemma placement mem : Placed mem -> exists c,
  linked_case = Some c /\ linked_word = case_word c /\ CallWords c mem /\ HandlerWord mem.
Proof.
  intro P. eexists. split; [vm_compute; reflexivity |]. split; [vm_compute; reflexivity |].
  unfold CallWords, HandlerWord. repeat split.
  all: rewrite placed_word; [vm_compute; reflexivity | exact P |
    intros i I; cbn [In] in I; repeat destruct I as [<- | I]; [discriminate .. | contradiction]].
Qed.

(* Results 1 to 4 for every input to the linked image, in the case its word
   selects. Required.v shows separately that this word is the ECALL. *)
Theorem linked_image v p mem : Placed mem -> exists c,
  linked_case = Some c /\ linked_word = case_word c /\
  TrapEntry c mem (profile_regs false v p) p /\ HandlerStart c mem (profile_regs false v p) p.
Proof.
  intro P. destruct (placement mem P) as (c & L & E & W & H). exists c.
  split; [exact L |]. split; [exact E |].
  split; [exact (through_entry c v p mem W) | exact (through_handler c v p mem W H)].
Qed.

(* The linked image runs to trap entry. Its cause depends on its own word. *)
Definition linked_cause : Z :=
  match linked_case with Some c => case_cause c false | None => 0 end.
Theorem linked_entry v p mem : Placed mem -> exists t es,
  exec mem (profile_regs false v p) three_calls = Some (false, false, false, t, es) /\
  bv_unsigned (register_lookup mcause t) = linked_cause.
Proof.
  intro P. destruct (linked_image v p mem P) as (c & L & _ & R & _).
  destruct (three_finish _ _ _ _ R) as (es & E & _).
  exists (at_entry c (profile_regs false v p)), es. split; [exact E |].
  unfold linked_cause. rewrite L. exact (saved_cause _ _ _ (call_saved _ _ _ _ R)).
Qed.

(* The old cause is an interrupt and the old value is nonzero, so both
   clears are visible. *)
Definition trap_words : InitialWords :=
  {| old_x := Z_to_bv 64;
     old_hpm := fun _ => Z_to_bv 64 0;
     old_scratch := Z_to_bv 64 0;
     old_cause := Z_to_bv 64 0x8000000000000007;
     old_tval := Z_to_bv 64 1;
     old_cycle := Z_to_bv 64 17;
     old_instret := Z_to_bv 64 0xffffffffffffffff;
     old_time := Z_to_bv 64 0;
     old_next := Z_to_bv 64 0;
     old_increment := false |}.
Definition trap_regs p := profile_regs false trap_words p.

Definition visible s :=
  let word := fun r => bv_unsigned (register_lookup (R_bitvector_64 r) s) in
  [word PC; level (register_lookup cur_privilege s); word x5; word x6; word minstret;
   word mcause; word mepc; word mtval; word mstatus; word mscratch;
   word mip; word mcycle; word mtime; word mtvec].

Theorem trap_witness p :
  let s := trap_regs p in
  LegalSaves trap_words /\ Placed linked_ram /\
  exists c, linked_case = Some c /\ TrapEntry c linked_ram s p /\ HandlerStart c linked_ram s p /\
    visible (after_two s) = [0x80001004; 0; 42; 6; 1; 0x8000000000000007; 0x80001000; 1;
      0x200000080; 0; 0x80; 17; 0; 0x80000004] /\
    visible (at_entry c s) = [0x80000004; 3; 42; 6; 1; case_cause c false; 0x80001004; case_value c;
      0x200000000; 0; 0x80; 17; 0; 0x80000004] /\
    visible (at_start c s) = [0x80000008; 3; 42; 6; 2; case_cause c false; 0x80001004; case_value c;
      0x200000000; 42; 0x80; 17; 0; 0x80000004].
Proof.
  intro s.
  assert (Placed linked_ram) as P by apply layout.
  split; [cbn; tauto |]. split; [exact P |].
  destruct (linked_image trap_words p _ P) as (c & L & _ & T & H). exists c.
  split; [exact L |]. split; [exact T |]. split; [exact H |].
  destruct c, p; repeat split; vm_compute; reflexivity.
Qed.

(* Diagnostic evaluation on the linked image. Every field comes from running
   the calls, and none from the predicted states above. *)
Definition dispatched s :=
  match exec linked_ram s (dispatchInterrupt (register_lookup cur_privilege s)) with
  | Some (None,_,_) => 0
  | Some (Some _,_,_) => 1
  | None => 2
  end.
Fixpoint call_rows s (calls : list Z) : list Z :=
  match calls with
  | [] => []
  | index :: rest =>
    match exec linked_ram s (try_step index false),
          exec linked_ram (ready s) (run_hart_active index) with
    | Some (r, t, es), Some (Step_Execute (result, info), _, _) =>
      let word := fun x => bv_unsigned (register_lookup (R_bitvector_64 x) t) in
      [bv_unsigned (register_lookup PC s); level (instr_info_fetch_privilege info);
       flag (instr_info_fetch_trigger_reentrance info); bv_unsigned (instr_info_instbits info);
       match result with Retire_Success tt => 0 | Trap _ => 1 | Illegal_Instruction tt => 2 | _ => 3 end;
       dispatched (ready s); word PC; word nextPC; level (register_lookup cur_privilege t);
       word x5; word x6; word minstret; word mcycle; word mtime; word mip; word mstatus;
       word mcause; word mepc; word mtval; word mscratch; dispatched t; flag r;
       Z.of_nat (List.length es)] ++ call_rows t rest
    | _, _ => []
    end
  end.
Definition trap_summary p :=
  bv_unsigned (register_lookup mip (trap_regs p)) :: call_rows (trap_regs p) [0; 1; 2; 3].

Set Printing Depth 10000.
Eval vm_compute in trap_summary false.
Eval vm_compute in trap_summary true.
Check saved_values.
Check through_entry.
Check through_handler.
Check linked_image.
Check trap_witness.

Print Assumptions decoded_case.
Print Assumptions decoded_csrrw.
Print Assumptions concat_sum.
Print Assumptions interrupt_cleared.
Print Assumptions code_written.
Print Assumptions direct_vector.
Print Assumptions saved_family.
Print Assumptions handler_saves.
Print Assumptions saved_values.
Print Assumptions prefix_read.
Print Assumptions prefix_write.
Print Assumptions before_active.
Print Assumptions cut_performs.
Print Assumptions active_trap.
Print Assumptions delivered.
Print Assumptions cut_trap.
Print Assumptions call_trap.
Print Assumptions active_csrrw.
Print Assumptions retires.
Print Assumptions cut_csrrw.
Print Assumptions call_csrrw.
Print Assumptions site_call.
Print Assumptions site_vector.
Print Assumptions quiet.
Print Assumptions updated_elsewhere.
Print Assumptions updated_frame.
Print Assumptions trap_frames.
Print Assumptions carried.
Print Assumptions and_then_performs.
Print Assumptions counted.
Print Assumptions pair_performs.
Print Assumptions through_entry.
Print Assumptions through_handler.
Print Assumptions layout.
Print Assumptions placed_word.
Print Assumptions placement.
Print Assumptions linked_image.
Print Assumptions linked_entry.
Print Assumptions trap_witness.
