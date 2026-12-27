From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Linked Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Files Steps.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* K0.7. One complete call at every allowed base b. The handler advances the
   saved PC, sets a constant result and returns, and User resumes. *)

(* The advance is the only difference between the two admitted handlers. *)
Inductive HandlerCase := AdvanceCase | RepeatCase.
Definition step_of c := match c with AdvanceCase => 4 | RepeatCase => 0 end.
Definition step_word c := match c with AdvanceCase => 0x00450513 | RepeatCase => 0x00050513 end.

Definition reg i := Regidx (Z_to_bv 5 i).
Definition set_x5 := ITYPE (Z_to_bv 12 42, reg 0, reg 5, ADDI).
Definition read_mepc := CSRReg (Z_to_bv 12 0x341, reg 0, reg 10, CSRRS).
Definition advance c := ITYPE (Z_to_bv 12 (step_of c), reg 10, reg 10, ADDI).
Definition write_mepc := CSRReg (Z_to_bv 12 0x341, reg 10, reg 0, CSRRW).
Definition set_result := ITYPE (Z_to_bv 12 291, reg 0, reg 10, ADDI).
Definition own_address := UTYPE (Z_to_bv 20 0, reg 11, AUIPC).

Local Ltac encoded :=
  constructor; vm_compute; repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Lemma mret_encodes : Encodes 0x30200073 (MRET tt). Proof. encoded. Qed.
Lemma set_x5_encodes : Encodes 0x02a00293 set_x5. Proof. encoded. Qed.
Lemma read_mepc_encodes : Encodes 0x34102573 read_mepc. Proof. encoded. Qed.
Lemma advance_encodes c : Encodes (step_word c) (advance c). Proof. destruct c; encoded. Qed.
Lemma write_mepc_encodes : Encodes 0x34151073 write_mepc. Proof. encoded. Qed.
Lemma set_result_encodes : Encodes 0x12300513 set_result. Proof. encoded. Qed.
Lemma own_address_encodes : Encodes 0x00000597 own_address. Proof. encoded. Qed.

(* What each instruction does to an arbitrary register file. *)
Local Ltac peek := eapply performs_read; [through_writes |].
Local Ltac put_value := eapply performs_write; [first [reflexivity | apply bv_eq; reflexivity] |].
Local Ltac put_aligned D := eapply performs_write; [exact (aligned_word _ D) |].
Local Ltac finish := apply performs_done; reflexivity.

(* The status before and after a return to User, with MIE clear throughout. *)
Definition trapped_status := Z_to_bv 64 0x200000000.
Definition return_writes target : list update :=
  [put_reg mstatus trapped_status; put_reg mstatus after_status; put_reg cur_privilege User;
   put_reg mstatus after_status; put_reg mstatus after_status; put_reg mstatus after_status;
   put_reg nextPC (Z_to_bv 64 target)].
Lemma does_mret mem s target : target mod 4 = 0 ->
  register_lookup cur_privilege s = Machine -> register_lookup mstatus s = trapped_status ->
  register_lookup misa s = Z_to_bv 64 0x8000000000100100 -> register_lookup mepc s = Z_to_bv 64 target ->
  Performs mem s (execute (MRET tt)) (Retire_Success tt) (return_writes target) [] 24.
Proof.
  intros D P S I E. do 4 peek. put_value. peek. put_value. do 3 peek. put_value. do 2 peek. put_value. peek. put_value.
  do 2 peek. put_value. do 4 peek. put_aligned D. finish.
Qed.
Lemma does_set_x5 mem s :
  Performs mem s (execute set_x5) (Retire_Success tt) [put_reg x5 (Z_to_bv 64 42)] [] 1.
Proof. put_value. finish. Qed.
Lemma does_read_mepc mem s w : w mod 4 = 0 ->
  register_lookup cur_privilege s = Machine -> register_lookup mepc s = Z_to_bv 64 w ->
  Performs mem s (execute read_mepc) (Retire_Success tt) [put_reg x10 (Z_to_bv 64 w)] [] 4.
Proof. intros D P E. do 3 peek. put_aligned D. finish. Qed.
Lemma does_advance c mem s w : register_lookup x10 s = Z_to_bv 64 w ->
  Performs mem s (execute (advance c)) (Retire_Success tt) [put_reg x10 (Z_to_bv 64 (w + step_of c))] [] 2.
Proof.
  intro X. peek. eapply performs_write; [|finish].
  destruct c; [change (add_vec (n := 64) (Z_to_bv 64 w) (Z_to_bv 64 4) = Z_to_bv 64 (w + 4)) |
    change (add_vec (n := 64) (Z_to_bv 64 w) (Z_to_bv 64 0) = Z_to_bv 64 (w + 0))]; apply add_word.
Qed.
Lemma does_write_mepc mem s w : w mod 4 = 0 ->
  register_lookup cur_privilege s = Machine -> register_lookup x10 s = Z_to_bv 64 w ->
  Performs mem s (execute write_mepc) (Retire_Success tt) [put_reg mepc (Z_to_bv 64 w)] [] 4.
Proof. intros D P X. do 3 peek. put_aligned D. finish. Qed.
Lemma does_set_result mem s :
  Performs mem s (execute set_result) (Retire_Success tt) [put_reg x10 (Z_to_bv 64 291)] [] 1.
Proof. put_value. finish. Qed.
Lemma does_own_address mem s a : register_lookup PC s = Z_to_bv 64 a ->
  Performs mem s (execute own_address) (Retire_Success tt) [put_reg x11 (Z_to_bv 64 a)] [] 2.
Proof.
  intro P. peek. eapply performs_write; [|finish].
  change (add_vec (n := 64) (Z_to_bv 64 a) (Z_to_bv 64 0) = Z_to_bv 64 a). rewrite add_word, Z.add_0_r. reflexivity.
Qed.

(* Retired instructions, modulo 2^64. *)
Definition count (n : bv 64) k := Z_to_bv 64 (bv_unsigned n + k).
Lemma count_next n k : successor (count n k) = count n (k + 1).
Proof.
  unfold successor, count. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  rewrite Zplus_mod_idemp_l, Z.add_assoc. reflexivity.
Qed.

(* The handler, from any state at T whose saved PC is an aligned word w. No
   address of the program appears in what it saves or where it returns. *)
Definition handler b c w n k (pending : bool) : list Row :=
  [retiring (b + 4) (b + 8) true 0x34102573 read_mepc [put_reg x10 (Z_to_bv 64 w)] (b + 8)
     (count n (k + 1)) (if pending then 136 else 138)%nat;
   retiring (b + 8) (b + 12) true (step_word c) (advance c) [put_reg x10 (Z_to_bv 64 (w + step_of c))] (b + 12)
     (count n (k + 2)) 134;
   retiring (b + 12) (b + 16) true 0x34151073 write_mepc [put_reg mepc (Z_to_bv 64 (w + step_of c))] (b + 16)
     (count n (k + 3)) 136;
   retiring (b + 16) (b + 20) true 0x12300513 set_result [put_reg x10 (Z_to_bv 64 291)] (b + 20)
     (count n (k + 4)) 133;
   retiring (b + 20) (b + 24) true 0x30200073 (MRET tt) (return_writes (w + step_of c)) (w + step_of c)
     (count n (k + 5)) 156].
Record HandlerWords b c mem : Prop := {
  word_read : read_le32 mem (b + 4) = 0x34102573;
  word_advance : read_le32 mem (b + 8) = step_word c;
  word_write : read_le32 mem (b + 12) = 0x34151073;
  word_result : read_le32 mem (b + 16) = 0x12300513;
  word_return : read_le32 mem (b + 20) = 0x30200073
}.

(* Facts about the state a predicted call leaves, from those before it. *)
Local Ltac later := cbn [row_writes retiring trapping]; unfold opening, return_writes; through_writes.
Local Ltac at_later := constructor; [constructor|..]; later.
Local Ltac counts := cbn [row_writes retiring trapping]; unfold opening, return_writes, ready, rsample;
  cbn [updated List.fold_left List.app projT1 projT2 put_reg];
  repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity];
  etransitivity; [apply (f_equal successor); first [eassumption | reflexivity] | rewrite count_next; f_equal; lia].
Local Ltac retired code effect :=
  eapply retires_call; [at_later | | exact code | eassumption | lia | effect | later .. | counts |
    first [reflexivity | match goal with |- context [if ?p then _ else _] => destruct p; reflexivity end]].

Lemma handler_calls b c w n k p s mem index :
  Allowed b -> HandlerWords b c mem -> w mod 4 = 0 -> At b s p (b + 4) true false ->
  register_lookup mepc s = Z_to_bv 64 w -> register_lookup minstret s = count n k ->
  Calls mem index p s (handler b c w n k p).
Proof.
  intros A [L1 L2 L3 L4 L5] D S E C.
  assert ((w + step_of c) mod 4 = 0) as D' by (destruct c; cbn [step_of]; Z.to_euclidean_division_equations; lia).
  assert (forall o, o mod 4 = 0 -> 0 <= o /\ o + 4 <= 4096 -> Inside b (b + o) true) as I
    by (intros; apply inside; assumption).
  at_facts S. cbn [Calls handler].
  split; [retired read_mepc_encodes ltac:(apply does_read_mepc; [exact D | later ..]) |
  split; [retired (advance_encodes c) ltac:(apply does_advance; later) |
  split; [retired write_mepc_encodes ltac:(apply does_write_mepc; [exact D' | later ..]) |
  split; [retired set_result_encodes ltac:(apply does_set_result) |
  split; [retired mret_encodes ltac:(apply does_mret; [exact D' | later ..]) | exact Logic.I]]]]].
  all: apply I; [reflexivity | lia].
Qed.

(* The handler from an arbitrary saved PC. The return address is the saved
   one plus the step, so no address of the program can be its source. *)
Definition handler_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_Privilege cur_privilege; R_bitvector_64 mstatus;
   R_bitvector_64 mepc; R_bitvector_64 x10; R_bitvector_64 minstret; R_bitvector_64 mip;
   R_bool minstret_increment; R_k03_pair_written_event_index written_event_index].
Record Returned c w n k t : Prop := {
  return_address : register_lookup PC t = Z_to_bv 64 (w + step_of c) /\
    register_lookup nextPC t = Z_to_bv 64 (w + step_of c) /\
    register_lookup mepc t = Z_to_bv 64 (w + step_of c);
  return_mode : register_lookup cur_privilege t = User /\ register_lookup mstatus t = after_status /\
    register_lookup hart_state t = HART_ACTIVE tt;
  return_value : bv_unsigned (register_lookup x10 t) = 291;
  return_count : register_lookup minstret t = count n (k + 5)
}.
Theorem saved_pc_returns b c w n k p s mem index :
  Allowed b -> HandlerWords b c mem -> w mod 4 = 0 -> At b s p (b + 4) true false ->
  register_lookup mepc s = Z_to_bv 64 w -> register_lookup minstret s = count n k ->
  let rows := handler b c w n k p in let t := after rows s in
  Calls mem index p s rows /\
  Finished mem s (calls index 5) (List.repeat false 5) t (all_writes rows) (map row_bus rows) (if p then 695 else 697) /\
  Returned c w n k t /\ frame s t handler_changes.
Proof.
  intros A L D S E C rows t. pose proof (handler_calls b c w n k p s mem index A L D S E C) as H.
  split; [exact H |]. split; [|split].
  - pose proof (calls_finish mem rows index p s H) as F. destruct p; exact F.
  - at_facts S. unfold t, rows. cbn [after handler]. constructor;
      [split; [|split]; later | split; [|split]; later | | later].
    etransitivity; [apply f_equal; later | reflexivity].
  - unfold t. rewrite after_updated. apply (updated_frame _ _ _ []); [|contradiction].
    intros r I. cbn in I |- *. tauto.
Qed.

(* K0.5's start state as a function of its three addresses and the encoded
   User window. It is taken from that definition, so nothing else differs. *)
Definition start_from : InitialWords -> bool -> bv 64 -> bv 64 -> bv 64 -> Z -> regstate :=
  ltac:(let f := eval cbv beta delta [profile_regs profile_word slot_addr] in (fun v p => profile_regs false v p) in
        let g := eval pattern base_pc, trap_pc, user_pc, 0x200005ff in f in
        lazymatch g with ?h _ _ _ _ => exact (fun v p entry vector user limit => h entry vector user limit v p) end).
Definition start b v p :=
  start_from v p (Z_to_bv 64 b) (Z_to_bv 64 (b + 4)) (Z_to_bv 64 (b + 4096)) (b / 4 + 1535).
Definition first_base := 0x80000000.

Lemma first_start v p : start first_base v p = profile_regs false v p.
Proof. reflexivity. Qed.
Lemma start_at b v p : At b (start b v p) p b true false.
Proof. constructor; [constructor; reflexivity | reflexivity ..]. Qed.

(* The moved fields are values that the generated CSR writes accept as they
   are, at every allowed base. *)
Lemma start_legal b v p : Allowed b ->
  let s := start b v p in
  let cfg := fun i => vec_access_dec (register_lookup pmpcfg_n s) i in
  legalize_tvec (Z_to_bv 64 0) (register_lookup mtvec s) plat_mtvec_direct_mode_supported
    plat_mtvec_direct_base_alignment_exp plat_mtvec_vectored_mode_supported
    plat_mtvec_vectored_base_alignment_exp = Ret (register_lookup mtvec s) /\
  legalize_xepc (register_lookup mepc s) = Ret (register_lookup mepc s) /\
  pmpWriteAddr (pmpLocked (cfg 0)) (pmpTORLocked (cfg 1)) (Z_to_bv 64 0) (slots_at b 0) = slots_at b 0 /\
  register_lookup pmpaddr_n s = vec_init_fn 64 (slots_at b).
Proof.
  intros (D & L & H) s cfg.
  assert ((b + 4096) mod 4 = 0) as D' by (Z.to_euclidean_division_equations; lia).
  split; [|split; [|split; [|reflexivity]]].
  - assert (_get_Mtvec_Mode (Z_to_bv 64 (b + 4)) = Z_to_bv 2 0) as E.
    { apply bv_eq. change (bv_unsigned (bv_extract 0 2 (Z_to_bv 64 (b + 4))) = 0).
      rewrite bv_extract_unsigned, word_value by (unfold Word; lia). change (Z.of_N 0) with 0. rewrite Z.shiftr_0_r.
      unfold bv_wrap. change (bv_modulus 2) with 4. Z.to_euclidean_division_equations; lia. }
    change (register_lookup mtvec s) with (Z_to_bv 64 (b + 4)). unfold legalize_tvec, Mk_Mtvec. rewrite E.
    change (trapVectorMode_forwards (Z_to_bv 2 0)) with TV_Direct.
    cbv beta iota delta [Defs.bind iMon_bind returnM Defs.returnm plat_mtvec_direct_mode_supported].
    rewrite E. reflexivity.
  - transitivity (Ret (update_subrange_vec_dec (n := 64) (Z_to_bv 64 (b + 4096)) 1 0 (Z_to_bv 2 0)) : M (mword 64));
      [reflexivity | rewrite (aligned_word _ D'); reflexivity].
  - transitivity (bv_zero_extend 64 (bv_extract 0 54 (slots_at b 0))); [reflexivity |].
    unfold slots_at. cbn [Z.eqb]. set (x := b / 4 + 1535).
    assert (0 <= x < 18014398509481984) as X by (unfold x; Z.to_euclidean_division_equations; lia).
    assert (Word x) as V by (unfold Word; lia).
    apply bv_eq. etransitivity; [|symmetry; exact (word_value x V)].
    rewrite bv_zero_extend_unsigned, bv_extract_unsigned, word_value by first [exact V | discriminate].
    change (Z.of_N 0) with 0. rewrite Z.shiftr_0_r. exact (Z.mod_small _ _ X).
Qed.

(* The nine calls. The saved PC of the call is b + 4100, so the handler
   returns to the next instruction or, without the advance, to the call. *)
Definition user_rows b n (pending : bool) : list Row :=
  [retiring b (b + 4) true 0x30200073 (MRET tt) (return_writes (b + 4096)) (b + 4096)
     (count n 1) (if pending then 156 else 158)%nat;
   retiring (b + 4096) (b + 4100) false 0x02a00293 set_x5 [put_reg x5 (Z_to_bv 64 42)] (b + 4100) (count n 2) 57].
Definition call_row b old : Row := trapping (b + 4100) (b + 4104) (b + 4) old.
Definition entry_rows b old n pending := user_rows b n pending ++ [call_row b old].
Definition resumed_row b c n : Row :=
  match c with
  | AdvanceCase => retiring (b + 4104) (b + 4108) false 0x00000597 own_address
      [put_reg x11 (Z_to_bv 64 (b + 4104))] (b + 4108) (count n 8) 58
  | RepeatCase => trapping (b + 4100) (b + 4104) (b + 4) (Z_to_bv 64 8)
  end.
Definition rows b c v p : list Row :=
  entry_rows b (old_cause v) (old_instret v) p ++ handler b c (b + 4100) (old_instret v) 2 true ++
  [resumed_row b c (old_instret v)].
Definition return_offset c := 4100 + step_of c.
Definition total c (pending : bool) :=
  (match c with AdvanceCase => if pending then 1053 else 1055 | RepeatCase => if pending then 1082 else 1084 end)%nat.

Record Loaded b c mem : Prop := {
  word_enter : read_le32 mem b = 0x30200073;
  words_handler : HandlerWords b c mem;
  word_x5 : read_le32 mem (b + 4096) = 0x02a00293;
  word_call : read_le32 mem (b + 4100) = call_word;
  word_resume : read_le32 mem (b + 4104) = 0x00000597
}.

Lemma returned_pc b c : Z_to_bv 64 (b + 4100 + step_of c) = Z_to_bv 64 (b + return_offset c).
Proof. unfold return_offset. rewrite Z.add_assoc. reflexivity. Qed.
(* E is the state at trap entry. R is the state after the return, before
   anything is fetched there. These are notations, because the kernel compares
   two names for one state by computing both, which does not finish. *)
Notation state_at_trap b v p := (after (entry_rows b (old_cause v) (old_instret v) p) (start b v p)).
Notation state_returned b c v p := (after (handler b c (b + 4100) (old_instret v) 2 true) (state_at_trap b v p)).
Lemma at_entered b v p : At b (state_at_trap b v p) true (b + 4) true false.
Proof. constructor; [constructor; reflexivity | reflexivity ..]. Qed.
Lemma at_returned b c v p : At b (state_returned b c v p) true (b + return_offset c) false true.
Proof. constructor; [constructor; reflexivity | rewrite <- returned_pc; reflexivity | reflexivity ..]. Qed.
Lemma user_side b o : Allowed b -> o mod 4 = 0 -> 4096 <= o /\ o + 4 <= 8192 -> Inside b (b + o) false.
Proof. intros A M I. apply inside; [assumption .. | lia]. Qed.
Lemma entry_calls b c v p mem : Allowed b -> Loaded b c mem ->
  Calls mem 0 p (start b v p) (entry_rows b (old_cause v) (old_instret v) p).
Proof.
  intros A [L0 _ L5 L6 _].
  assert ((b + 4096) mod 4 = 0) as D by (destruct A as (D & _); Z.to_euclidean_division_equations; lia).
  split; [|split; [|split; [|exact Logic.I]]].
  - eapply (retires_call _ b _ p b _ true false); [apply start_at | | exact mret_encodes | exact L0 | reflexivity |
      apply does_mret; [exact D | reflexivity ..] | reflexivity .. | destruct p; reflexivity].
    rewrite <- (Z.add_0_r b) at 2. apply inside; [exact A | reflexivity | lia].
  - eapply (retires_call _ b _ true _ _ false true);
      [constructor; [constructor; reflexivity | reflexivity ..] | apply user_side; [exact A | reflexivity | lia] |
       exact set_x5_encodes | exact L5 | lia | apply does_set_x5 | reflexivity .. | exact (count_next _ 1) | reflexivity].
  - eapply (traps_call _ b _ (b + 4100) _ true);
      [constructor; [constructor; reflexivity | reflexivity ..] | apply user_side; [exact A | reflexivity | lia] |
       exact L6 | lia | reflexivity].
Qed.
Lemma resumed_call b c v p mem index : Allowed b -> Loaded b c mem ->
  Call mem index true (state_returned b c v p) (resumed_row b c (old_instret v)).
Proof.
  intros A [_ _ _ L6 L7]. pose proof (at_returned b c v p) as S.
  assert (register_lookup minstret (state_returned b c v p) = count (old_instret v) 7) as C by reflexivity.
  assert (register_lookup mcause (state_returned b c v p) = Z_to_bv 64 8) as O by reflexivity.
  revert S C O. generalize (state_returned b c v p) as s. intros s S C O. destruct c.
  - pose proof S as Q. at_facts Q.
    eapply (retires_call _ b _ true _ _ false true); [exact S | apply user_side; [exact A | reflexivity | lia] |
      exact own_address_encodes | exact L7 | lia | apply does_own_address; through_writes | through_writes .. | counts | reflexivity].
  - eapply (traps_call _ b _ (b + 4100) _ true);
      [exact S | apply user_side; [exact A | reflexivity | lia] | exact L6 | lia | exact O].
Qed.
Lemma round_calls b c v p mem : Allowed b -> Loaded b c mem -> Calls mem 0 p (start b v p) (rows b c v p).
Proof.
  intros A L. pose proof (fun index => resumed_call b c v p mem index A L) as R.
  apply calls_app; [exact (entry_calls b c v p mem A L) | discriminate |].
  apply calls_app; [|discriminate | split; [apply R | exact Logic.I]].
  apply handler_calls; [exact A | exact (words_handler _ _ _ L) | | apply at_entered | reflexivity ..].
  destruct A as (D & _). Z.to_euclidean_division_equations; lia.
Qed.

(* S2 is the state before the ECALL. *)
Notation state_calling b v p := (after (user_rows b (old_instret v) p) (start b v p)).
Notation state_resumed b c v p := (updated (row_writes (resumed_row b c (old_instret v))) (state_returned b c v p)).

(* From before the ECALL to after the return only these may differ. The
   status, the privilege and every integer register but x10 are restored or
   untouched. No call writes memory, so RAM is the same throughout. *)
Definition call_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_bitvector_64 x10; R_bitvector_64 mepc;
   R_bitvector_64 mcause; R_bitvector_64 mtval; R_bitvector_64 minstret].
Definition resumed_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_bitvector_64 x11; R_bitvector_64 minstret].
Local Ltac same_values := intros r I; cbn [In] in I; repeat destruct I as [<- | I]; try contradiction; reflexivity.
Lemma caller_frame b c v p : frame (state_calling b v p) (state_returned b c v p) call_changes.
Proof.
  unfold entry_rows. rewrite (after_app (user_rows _ _ _) [_]), <- (after_app [_] (handler _ _ _ _ _ _)), (after_updated ([_] ++ _)).
  apply (updated_frame _ _ _ [R_bitvector_64 mip; R_bool minstret_increment; R_bitvector_64 mstatus;
    R_Privilege cur_privilege; R_bitvector_64 mtval2; R_bitvector_64 mtinst;
    R_k03_pair_written_event_index written_event_index]).
  - intros r I. cbn in I |- *. tauto.
  - same_values.
Qed.
Lemma resumed_frame b v p : frame (state_returned b AdvanceCase v p) (state_resumed b AdvanceCase v p) resumed_changes.
Proof.
  apply (updated_frame _ _ _ [R_bitvector_64 mip; R_bool minstret_increment;
    R_k03_pair_written_event_index written_event_index]).
  - intros r I. cbn in I |- *. tauto.
  - same_values.
Qed.

(* A pending timer is masked after every call, in User by the enables. *)
Lemma always_quiet b c v p mem k : (k < 9)%nat ->
  Quiet mem (after (firstn (S k) (rows b c v p)) (start b v p)).
Proof.
  intro K. do 9 (destruct k as [|k]; [destruct c; apply quiet; reflexivity |]). lia.
Qed.

(* What the caller sees at R, and what the instruction there shows. *)
Record CallResult b c v r : Prop := {
  back_in_user : register_lookup PC r = Z_to_bv 64 (b + return_offset c) /\
    register_lookup nextPC r = Z_to_bv 64 (b + return_offset c) /\ register_lookup cur_privilege r = User;
  constant_result : bv_unsigned (register_lookup x10 r) = 291;
  saved_state : register_lookup mepc r = Z_to_bv 64 (b + return_offset c) /\
    bv_unsigned (register_lookup mcause r) = 8 /\ bv_unsigned (register_lookup mtval r) = 0 /\
    bv_unsigned (register_lookup mstatus r) = 0x200000080;
  seven_retired : register_lookup minstret r = count (old_instret v) 7
}.
Lemma call_result b c v p : CallResult b c v (state_returned b c v p).
Proof.
  constructor; [split; [|split] | | split; [|split; [|split]] |]; try reflexivity.
  all: unfold return_offset; rewrite Z.add_assoc; reflexivity.
Qed.

Record RoundTrip b c mem v p : Prop := {
  each_call : Calls mem 0 p (start b v p) (rows b c v p);
  whole_trip : Finished mem (start b v p) (calls 0 9) (List.repeat false 9) (state_resumed b c v p)
    (all_writes (rows b c v p)) (map row_bus (rows b c v p)) (total c p);
  trip_result : CallResult b c v (state_returned b c v p);
  trip_frame : frame (state_calling b v p) (state_returned b c v p) call_changes;
  trip_quiet : forall k, (k < 9)%nat -> Quiet mem (after (firstn (S k) (rows b c v p)) (start b v p))
}.
Lemma resumed_last b c v p : after (rows b c v p) (start b v p) = state_resumed b c v p.
Proof. unfold rows. rewrite after_app, after_app. reflexivity. Qed.
Theorem round_trip b c v p mem : Allowed b -> Loaded b c mem -> RoundTrip b c mem v p.
Proof.
  intros A L. pose proof (round_calls b c v p mem A L) as C. constructor.
  - exact C.
  - pose proof (calls_finish mem _ 0 p _ C) as F. rewrite resumed_last in F. destruct c, p; exact F.
  - apply call_result.
  - apply caller_frame.
  - intros k K. exact (always_quiet b c v p mem k K).
Qed.

(* The address-dependent instruction at every allowed base: each fetch check,
   the active step and its effect. *)
Theorem resumed_instruction b v p mem : Allowed b -> Loaded b AdvanceCase mem ->
  let r := ready (state_returned b AdvanceCase v p) in let d := state_resumed b AdvanceCase v p in
  (SiteFacts mem r (b + 4104) User (Z_to_bv 32 0x00000597) /\ pmp_match r 0 (Z_to_bv 64 (b + 4104)) = Ret PMP_Match /\
   pmpCheckRWX (vec_access_dec (register_lookup pmpcfg_n r) 0) (InstructionFetch tt) = Ret true) /\
  Performs mem r (run_hart_active 8) (Step_Execute (Retire_Success tt, info false 0x00000597 own_address))
    [put_reg nextPC (Z_to_bv 64 (b + 4108)); put_reg x11 (Z_to_bv 64 (b + 4104))]
    [bus_event (b + 4104) (Z_to_bv 32 0x00000597)] 36 /\
  bv_unsigned (register_lookup x11 d) = b + 4104 /\ bv_unsigned (register_lookup PC d) = b + 4108 /\
  register_lookup minstret d = count (old_instret v) 8 /\
  frame (state_returned b AdvanceCase v p) d resumed_changes.
Proof.
  intros A L r d. pose proof (at_ready _ _ _ _ _ _ (at_returned b AdvanceCase v p)) as S.
  pose proof (user_side b 4104 A eq_refl ltac:(lia)) as I. pose proof (word_resume _ _ _ L) as W.
  split; [exact (user_site mem b r true (b + 4104) true _ _ S I own_address_encodes W) |].
  split; [apply (active mem b r true (b + 4104) (b + 4108) false true _ _ _ 8 [_] 2 S I own_address_encodes W);
    [lia | apply does_own_address; destruct S as [_ C _ _ _]; through_writes | exact Logic.I] |].
  destruct A as (_ & Lo & Hi).
  split; [exact (word_value (b + 4104) ltac:(unfold Word; lia)) |].
  split; [exact (word_value (b + 4108) ltac:(unfold Word; lia)) |].
  split; [reflexivity | exact (resumed_frame b v p)].
Qed.

(* K0.6 proved the first three calls at the first base in its own way. Its
   theorem applies to this image, and its trap state E is S3 here. *)
Lemma same_state mem s index p row rest t es :
  Calls mem index p s (row :: rest) -> exec mem s (try_step index false) = Some (false, t, es) ->
  updated (row_writes row) s = t.
Proof.
  intros [C _] E. destruct (call_performs _ _ _ _ _ C) as (fs & F & _).
  rewrite E in F. injection F as <- _. reflexivity.
Qed.
Theorem agrees_with_k06 c v p mem : Loaded first_base c mem ->
  TrapEntry EcallCase mem (profile_regs false v p) p /\
  state_at_trap first_base v p = at_entry EcallCase (profile_regs false v p).
Proof.
  intro L. assert (Allowed first_base) as A by (unfold Allowed, first_base; repeat split; discriminate).
  assert (CallWords EcallCase mem) as W
    by (split; [exact (word_enter _ _ _ L) | split; [exact (word_x5 _ _ _ L) | exact (word_call _ _ _ L)]]).
  pose proof (through_entry EcallCase v p mem W) as T. split; [exact T |].
  pose proof (entry_calls first_base c v p mem A L) as C. unfold entry_rows, user_rows in C |- *.
  cbn [List.app after] in C |- *. rewrite first_start in C |- *.
  pose proof (same_state _ _ _ _ _ _ _ _ C (mret_call _ _ _ _ T)) as E1. destruct C as [_ C]. rewrite E1 in C |- *.
  pose proof (same_state _ _ _ _ _ _ _ _ C (addi_call _ _ _ _ T)) as E2. destruct C as [_ C]. rewrite E2 in C |- *.
  destruct (call_enters _ _ _ _ T) as (es & E & _). exact (same_state _ _ _ _ _ _ _ _ C E).
Qed.

(* Only the rest looks at the linked files. Each gives its entry, the bytes
   of its two loads and a zero-filled rest of the User page. *)
Record File := { machine_bytes : list Z; user_bytes : list Z }.
Definition linked : list (Z * File) :=
  [(first_entry, {| machine_bytes := first_machine; user_bytes := first_user |});
   (second_entry, {| machine_bytes := second_machine; user_bytes := second_user |})].
Definition file_at f o : option (bv 8) :=
  if (0 <=? o) && (o <? 24) then option_map (Z_to_bv 8) (nth_error (machine_bytes f) (Z.to_nat o))
  else if (4096 <=? o) && (o <? 4108) then option_map (Z_to_bv 8) (nth_error (user_bytes f) (Z.to_nat (o - 4096)))
  else if (4108 <=? o) && (o <? 8192) then Some (Z_to_bv 8 0)
  else None.
Definition Holds b f (mem : ram) : Prop := forall o x, file_at f o = Some x -> mem (b + o) = x.
Definition held_over b f (other : ram) : ram :=
  fun a => match file_at f (a - b) with Some x => x | None => other a end.
Definition word_at f o := read_le32 (fun i => match file_at f i with Some x => x | None => Z_to_bv 8 0 end) o.
(* The bytes select the case. Any third word leaves it undefined. *)
Definition file_case f : option HandlerCase :=
  if word_at f 8 =? step_word AdvanceCase then Some AdvanceCase else
  if word_at f 8 =? step_word RepeatCase then Some RepeatCase else None.

Lemma file_layout b f other :
  (forall o, 4108 <= o < 8192 -> file_at f o = Some (Z_to_bv 8 0)) /\
  (forall o, o < 0 \/ 24 <= o < 4096 \/ 8192 <= o -> file_at f o = None) /\
  Holds b f (held_over b f other) /\
  forall a, file_at f (a - b) = None -> held_over b f other a = other a.
Proof.
  split; [|split; [|split]].
  1, 2: intros o R; unfold file_at; repeat match goal with |- context [(?l <=? o) && (o <? ?u)] =>
    destruct (Z.leb_spec l o), (Z.ltb_spec o u); cbn [andb]; try lia end; reflexivity.
  - intros o x E. unfold held_over. replace (b + o - b) with o by lia. rewrite E. reflexivity.
  - intros a E. unfold held_over. rewrite E. reflexivity.
Qed.
Lemma held_word b f mem o : Holds b f mem ->
  (forall i, In i [0; 1; 2; 3] -> file_at f (o + i) <> None) -> read_le32 mem (b + o) = word_at f o.
Proof.
  intros P I. unfold word_at.
  assert (forall i, In i [0; 1; 2; 3] ->
    mem (b + o + i) = match file_at f (o + i) with Some x => x | None => Z_to_bv 8 0 end) as E.
  { intros i J. specialize (I i J). destruct (file_at f (o + i)) as [x|] eqn:F; [|contradiction].
    rewrite <- Z.add_assoc. exact (P _ _ F). }
  pose proof (E 0 ltac:(cbn; tauto)) as E0. rewrite !Z.add_0_r in E0.
  unfold read_le32. rewrite E0, (E 1), (E 2), (E 3) by (cbn; tauto). reflexivity.
Qed.
Lemma file_words b f mem : In (b, f) linked -> Holds b f mem -> exists c,
  file_case f = Some c /\ word_at f 8 = step_word c /\ Allowed b /\ Loaded b c mem.
Proof.
  intros I P. cbn [In linked] in I. destruct I as [I | [I | []]]; injection I as <- <-.
  all: eexists; split; [vm_compute; reflexivity |]; split; [vm_compute; reflexivity |].
  all: split; [unfold Allowed; repeat split; discriminate |].
  all: constructor; [|constructor| | |].
  all: match goal with |- read_le32 _ ?a = _ =>
    match a with ?b + ?o => idtac | ?b => rewrite <- (Z.add_0_r b) end end.
  all: rewrite (held_word _ _ _ _ P); [vm_compute; reflexivity |
    intros i J; cbn [In] in J; repeat destruct J as [<- | J]; [discriminate .. | contradiction]].
Qed.

(* Both files, every input and every RAM that holds the file. Resumed.v
   shows separately that the linked word is the advance. *)
Theorem linked_trips b f v p mem : In (b, f) linked -> Holds b f mem -> exists c,
  file_case f = Some c /\ word_at f 8 = step_word c /\ RoundTrip b c mem v p.
Proof.
  intros I P. destruct (file_words b f mem I P) as (c & E & W & A & L). exists c.
  split; [exact E | split; [exact W | exact (round_trip b c v p mem A L)]].
Qed.

(* The first eight calls of a linked file run to a return. Where it lands
   depends on the file's own word. *)
Definition linked_return f := match file_case f with Some c => return_offset c | None => 0 end.
Theorem linked_resume b f v p mem : In (b, f) linked -> Holds b f mem -> exists t es,
  exec mem (start b v p) (calls 0 8) = Some (List.repeat false 8, t, es) /\
  bv_unsigned (register_lookup PC t) - b = linked_return f.
Proof.
  intros I P. destruct (file_words b f mem I P) as (c & E & _ & A & L).
  assert (Calls mem 0 p (start b v p) (entry_rows b (old_cause v) (old_instret v) p ++
    handler b c (b + 4100) (old_instret v) 2 true)) as C.
  { apply calls_app; [exact (entry_calls b c v p mem A L) | discriminate |].
    apply handler_calls; [exact A | exact (words_handler _ _ _ L) | | apply at_entered | reflexivity ..].
    destruct A as (D & _). Z.to_euclidean_division_equations; lia. }
  destruct (calls_finish mem _ 0 p _ C) as (es & F & _). rewrite after_app in F.
  exists (state_returned b c v p), es. split; [exact F |].
  rewrite (proj1 (back_in_user _ _ _ _ (call_result b c v p))), word_value.
  - unfold linked_return. rewrite E. exact (Z.add_simpl_l _ _).
  - destruct A as (_ & Lo & Hi). unfold Word, return_offset, step_of. destruct c; lia.
Qed.

(* K0.6's witness words. The old cause is an interrupt and the old value is
   nonzero, so both clears are visible. *)
Definition file_ram b f := held_over b f (fun _ => Z_to_bv 8 0).
Definition seen r :=
  let word := fun q => bv_unsigned (register_lookup (R_bitvector_64 q) r) in
  [word PC; level (register_lookup cur_privilege r); word x5; word x10; word x11; word minstret;
   word mcause; word mepc; word mtval; word mstatus].
Theorem trip_witness b f p : In (b, f) linked -> exists c,
  let s := start b trap_words p in let u := b + 4096 in let back := b + return_offset c in
  let at_k := fun k => seen (after (firstn k (rows b c trap_words p)) s) in
  LegalSaves trap_words /\ Holds b f (file_ram b f) /\ file_case f = Some c /\
  RoundTrip b c (file_ram b f) trap_words p /\
  at_k 2%nat = [u + 4; 0; 42; 10; 11; 1; 0x8000000000000007; u; 1; 0x200000080] /\
  at_k 3%nat = [b + 4; 3; 42; 10; 11; 1; 8; u + 4; 0; 0x200000000] /\
  at_k 6%nat = [b + 16; 3; 42; back; 11; 4; 8; back; 0; 0x200000000] /\
  at_k 8%nat = [back; 0; 42; 291; 11; 6; 8; back; 0; 0x200000080] /\
  at_k 9%nat = match c with
    | AdvanceCase => [u + 12; 0; 42; 291; u + 8; 7; 8; back; 0; 0x200000080]
    | RepeatCase => [b + 4; 3; 42; 291; 11; 6; 8; u + 4; 0; 0x200000000] end.
Proof.
  intro I. pose proof (proj1 (proj2 (proj2 (file_layout b f (fun _ => Z_to_bv 8 0))))) as P.
  destruct (linked_trips b f trap_words p _ I P) as (c & E & _ & R). exists c.
  split; [cbn; tauto |]. split; [exact P |]. split; [exact E |]. split; [exact R |]. clear - I E.
  cbn [In linked] in I. destruct I as [I | [I | []]]; injection I as <- <-.
  all: destruct c; [|discriminate E] || (destruct c; [discriminate E|]).
  all: destruct p; repeat split; vm_compute; reflexivity.
Qed.

(* Diagnostic evaluation on each linked file. Every field comes from running
   the calls, and none from the predicted states above. *)
Definition interrupt_taken mem s :=
  match exec mem s (dispatchInterrupt (register_lookup cur_privilege s)) with
  | Some (None, _, _) => 0 | Some (Some _, _, _) => 1 | None => 2 end.
Fixpoint trip_rows mem s index n : list Z :=
  match n with
  | O => []
  | S m =>
    match exec mem s (try_step index false), exec mem (ready s) (run_hart_active index) with
    | Some (r, t, es), Some (Step_Execute (result, info), _, _) =>
      let word := fun q => bv_unsigned (register_lookup (R_bitvector_64 q) t) in
      [bv_unsigned (register_lookup PC s); level (instr_info_fetch_privilege info);
       flag (instr_info_fetch_trigger_reentrance info); bv_unsigned (instr_info_instbits info);
       match result with Retire_Success tt => 0 | Trap _ => 1 | _ => 2 end;
       interrupt_taken mem (ready s); word PC; word nextPC; level (register_lookup cur_privilege t);
       word x5; word x6; word x10; word x11; word minstret; word mcycle; word mtime; word mip; word mstatus;
       word mcause; word mepc; word mtval; word mscratch; interrupt_taken mem t; flag r;
       Z.of_nat (List.length es)] ++ trip_rows mem t (index + 1) m
    | _, _ => []
    end
  end.
Definition trip_summary p := map (fun '(b, f) => b :: bv_unsigned (register_lookup mip (start b trap_words p)) ::
  trip_rows (file_ram b f) (start b trap_words p) 0 9) linked.

Set Printing Depth 10000.
Eval vm_compute in trip_summary false.
Eval vm_compute in trip_summary true.
Check saved_pc_returns.
Check round_trip.
Check resumed_instruction.
Check agrees_with_k06.
Check linked_trips.
Check trip_witness.

Print Assumptions mret_encodes.
Print Assumptions set_x5_encodes.
Print Assumptions read_mepc_encodes.
Print Assumptions advance_encodes.
Print Assumptions write_mepc_encodes.
Print Assumptions set_result_encodes.
Print Assumptions own_address_encodes.
Print Assumptions does_mret.
Print Assumptions does_set_x5.
Print Assumptions does_read_mepc.
Print Assumptions does_advance.
Print Assumptions does_write_mepc.
Print Assumptions does_set_result.
Print Assumptions does_own_address.
Print Assumptions count_next.
Print Assumptions handler_calls.
Print Assumptions saved_pc_returns.
Print Assumptions first_start.
Print Assumptions start_at.
Print Assumptions start_legal.
Print Assumptions returned_pc.
Print Assumptions at_entered.
Print Assumptions at_returned.
Print Assumptions user_side.
Print Assumptions entry_calls.
Print Assumptions resumed_call.
Print Assumptions round_calls.
Print Assumptions caller_frame.
Print Assumptions resumed_frame.
Print Assumptions always_quiet.
Print Assumptions call_result.
Print Assumptions resumed_last.
Print Assumptions round_trip.
Print Assumptions resumed_instruction.
Print Assumptions same_state.
Print Assumptions agrees_with_k06.
Print Assumptions file_layout.
Print Assumptions held_word.
Print Assumptions file_words.
Print Assumptions linked_trips.
Print Assumptions linked_resume.
Print Assumptions trip_witness.
