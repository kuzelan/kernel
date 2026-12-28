(* K0.10. The instructions of the handler, among them the store that moves the
   deadline inside the model, and the entry for the ECALL. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
From K09 Require Import Loads Access Fault Program.
From K10 Require Import Clock.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition final_deadline := 0x2004000.
Definition save_x5 := CSRReg (Z_to_bv 12 0x340, xreg 5, xreg 5, CSRRW).
Definition read_cause := CSRReg (Z_to_bv 12 0x342, xreg 0, xreg 5, CSRRS).
Definition if_interrupt := BTYPE (Z_to_bv 13 24, xreg 0, xreg 5, BLT).
Definition read_return := CSRReg (Z_to_bv 12 0x341, xreg 0, xreg 5, CSRRS).
Definition step_return := ITYPE (Z_to_bv 12 4, xreg 5, xreg 5, ADDI).
Definition write_return := CSRReg (Z_to_bv 12 0x341, xreg 5, xreg 0, CSRRW).
Definition do_nothing := ITYPE (Z_to_bv 12 0, xreg 0, xreg 0, ADDI).
Definition jump_by o := JAL (Z_to_bv 21 o, xreg 0).
Definition timer_address := UTYPE (Z_to_bv 20 0x2004, xreg 5, LUI).
Definition move_deadline := STORE (Z_to_bv 12 0, xreg 5, xreg 5, 8).
Definition restore_x5 := CSRReg (Z_to_bv 12 0x340, xreg 0, xreg 5, CSRRS).
Local Ltac by_encoding :=
  constructor; vm_compute; repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Lemma save_x5_encodes : Encodes 0x340292f3 save_x5. Proof. by_encoding. Qed.
Lemma read_cause_encodes : Encodes 0x342022f3 read_cause. Proof. by_encoding. Qed.
Lemma if_interrupt_encodes : Encodes 0x0002cc63 if_interrupt. Proof. by_encoding. Qed.
Lemma read_return_encodes : Encodes 0x341022f3 read_return. Proof. by_encoding. Qed.
Lemma step_return_encodes : Encodes 0x00428293 step_return. Proof. by_encoding. Qed.
Lemma write_return_encodes : Encodes 0x34129073 write_return. Proof. by_encoding. Qed.
Lemma do_nothing_encodes : Encodes 0x00000013 do_nothing. Proof. by_encoding. Qed.
Lemma jump_over_encodes : Encodes 0x00c0006f (jump_by 12). Proof. by_encoding. Qed.
Lemma jump_early_encodes : Encodes 0x0040006f (jump_by 4). Proof. by_encoding. Qed.
Lemma stay_encodes : Encodes 0x0000006f (jump_by 0). Proof. by_encoding. Qed.
Lemma timer_address_encodes : Encodes 0x020042b7 timer_address. Proof. by_encoding. Qed.
Lemma move_deadline_encodes : Encodes 0x0052b023 move_deadline. Proof. by_encoding. Qed.
Lemma restore_x5_encodes : Encodes 0x340022f3 restore_x5. Proof. by_encoding. Qed.

(* The timer registers lie below every window. A range that matches one word
   and not the word before it starts at that word. *)
Lemma range_start f e a :
  pmpRangeMatch f e a 4 = PMP_Match -> pmpRangeMatch f e (a - 4) 4 = PMP_NoMatch -> f = a.
Proof.
  unfold pmpRangeMatch.
  destruct (Z.leb_spec (a + 4) f), (Z.leb_spec e a), (Z.leb_spec f a), (Z.leb_spec (a + 4) e); cbn [andb orb];
    intro X; try discriminate X.
  destruct (Z.leb_spec (a - 4 + 4) f), (Z.leb_spec e (a - 4)), (Z.leb_spec f (a - 4)), (Z.leb_spec (a - 4 + 4) e);
    cbn [andb orb]; intro Y; try discriminate Y; lia.
Qed.
Lemma device_unmatched b prev : Allowed b ->
  pmpMatchAddr (Physaddr (Z_to_bv 64 final_deadline)) (Z_to_bv 64 8) (Z_to_bv 8 0x1c) (Z_to_bv 64 (b / 4 + 1535))
    prev =
  Ret PMP_NoMatch.
Proof.
  intro A.
  assert (exists f e, forall a w, pmpMatchAddr (Physaddr a) w (Z_to_bv 8 0x1c) (Z_to_bv 64 (b / 4 + 1535)) prev =
    Ret (pmpRangeMatch f e (uint (a := 64) a) (uint (a := 64) w))) as (f & e & R)
    by (do 2 eexists; intros; reflexivity).
  pose proof A as (D & L & H).
  assert (InRam (b + 4096) /\ InRam (b + 4096 - 4)) as [K N]
    by (split; (split; [lia | Z.to_euclidean_division_equations; lia])).
  assert (Installed b 0x1c (b / 4 + 1535)) as I by (right; auto).
  pose proof (entry_match b 0x1c _ _ prev A K I) as X. pose proof (entry_match b 0x1c _ _ prev A N I) as Y.
  assert (forall x y : pmpAddrMatch, (Ret x : M pmpAddrMatch) = Ret y -> x = y) as J
    by (intros x y Q; exact (f_equal (fun m : M pmpAddrMatch => match m with Ret z => z | _ => x end) Q)).
  rewrite R in X, Y |- *. apply J in X, Y. unfold in_window in X, Y.
  rewrite uint_word in X, Y by (unfold Word; lia). rewrite uint_word by (unfold Word, final_deadline; lia).
  rewrite Z.leb_refl, (proj2 (Z.ltb_lt _ _)) in X by lia. rewrite (proj2 (Z.leb_gt _ (b + 4096 - 4))) in Y by lia.
  rewrite (range_start f e (b + 4096) X Y). unfold pmpRangeMatch. rewrite uint_word by (unfold Word; lia).
  rewrite (proj2 (Z.leb_le _ _)) by (unfold final_deadline; lia). reflexivity.
Qed.
Local Ltac used_slot r tac :=
  lazymatch goal with |- context [pmpMatchAddr ?a ?w ?c ?d ?e] =>
    replace (pmpMatchAddr a w c d e) with (Ret r : M pmpAddrMatch) by tac end; head_with to_test.
Local Ltac unused_slot := consume pmpcfg_n; consume pmpaddr_n; do 2 consume pmpcfg_n; consume pmpaddr_n;
  head_with to_test;
  used_slot PMP_NoMatch ltac:(reflexivity).
Lemma device_open mem s b : Allowed b -> Guarded 0x1c (b / 4 + 1535) s ->
  Performs mem s (pmpCheck (Physaddr (Z_to_bv 64 final_deadline)) 8 (Store Data) Machine) None [] [] 78.
Proof.
  intros A [C X]. do 2 consume pmpcfg_n; consume pmpaddr_n; head_with to_test.
  used_slot PMP_NoMatch ltac:(symmetry; apply device_unmatched; exact A). do 15 unused_slot.
  apply performs_done; reflexivity.
Qed.
(* Bring the test that decides what runs next to the front, and compute it. *)
Local Ltac expose t :=
  let h := eval lazy head beta iota zeta delta -[pmpCheck] in t in
  lazymatch h with
  | Next _ _ => h | Ret _ => h | pmpCheck _ _ _ _ => h
  | ?f ?m ?k => let n := expose m in constr:(f n k)
  | _ => h
  end.
Local Ltac test_in t :=
  lazymatch t with
  | match ?c with _ => _ end => c
  | ?f ?m ?k => test_in m
  end.
Local Ltac settle := head_as expose;
  lazymatch goal with |- Serves _ _ ?t _ _ _ _ =>
    let c := test_in t in let v := eval vm_compute in c in change c with v end.
Local Ltac run_on known := repeat first [eapply serves_read; [known |] | settle].
Local Ltac past_check K := run_on ltac:(eassumption); head_as expose;
  repeat lazymatch goal with |- context [pmpCheck (Physaddr (add_vec_int ?p ?o)) ?w ?a ?q] =>
    change (pmpCheck (Physaddr (add_vec_int p o)) w a q) with
      (pmpCheck (Physaddr (Z_to_bv 64 final_deadline)) 8 (Store Data) Machine) end;
  within K.
Lemma moves_deadline mem s b : Allowed b -> Guarded 0x1c (b / 4 + 1535) s -> Hart s ->
  register_lookup cur_privilege s = Machine -> register_lookup mstatus s = trapped_status ->
  register_lookup x5 s = Z_to_bv 64 final_deadline -> register_lookup mseccfg s = Z_to_bv 64 0 ->
  Serves mem s (execute move_deadline) (Retire_Success tt) [put_reg mtimecmp (Z_to_bv 64 final_deadline)] [] 175.
Proof.
  intros A G [] P S X Q. pose proof (device_open mem s b A G) as K%performs_serves.
  eapply serves_as; [do 2 past_check K; run_on ltac:(eassumption);
    eapply (serves_write _ _ (R_bitvector_64 mtimecmp) (Z_to_bv 64 final_deadline)); [apply bv_eq; vm_compute;
      reflexivity |];
    run_on ltac:(through_writes); apply performs_serves, performs_done; reflexivity | reflexivity ..].
Qed.

(* What each instruction of the handler does to an arbitrary register file. *)
Local Ltac glance := eapply performs_read; [through_writes |].
Local Ltac ends := apply performs_done; reflexivity.
Local Ltac place tac := eapply performs_write; [tac |].
Lemma does_save_x5 mem s : register_lookup cur_privilege s = Machine ->
  Performs mem s (execute save_x5) (Retire_Success tt)
    [put_reg mscratch (register_lookup x5 s); put_reg x5 (register_lookup mscratch s)] [] 7.
Proof. intro P. do 4 glance. place ltac:(reflexivity). glance. place ltac:(reflexivity). ends. Qed.
Lemma does_read_cause mem s : register_lookup cur_privilege s = Machine ->
  Performs mem s (execute read_cause) (Retire_Success tt) [put_reg x5 (register_lookup mcause s)] [] 4.
Proof. intro P. do 3 glance. place ltac:(reflexivity). ends. Qed.
Lemma does_restore_x5 mem s : register_lookup cur_privilege s = Machine ->
  Performs mem s (execute restore_x5) (Retire_Success tt) [put_reg x5 (register_lookup mscratch s)] [] 4.
Proof. intro P. do 3 glance. place ltac:(reflexivity). ends. Qed.
Lemma does_read_return mem s w : w mod 4 = 0 ->
  register_lookup cur_privilege s = Machine -> register_lookup mepc s = Z_to_bv 64 w ->
  Performs mem s (execute read_return) (Retire_Success tt) [put_reg x5 (Z_to_bv 64 w)] [] 4.
Proof. intros D P E. do 3 glance. place ltac:(exact (aligned_word _ D)). ends. Qed.
Lemma does_step_return mem s w : register_lookup x5 s = Z_to_bv 64 w ->
  Performs mem s (execute step_return) (Retire_Success tt) [put_reg x5 (Z_to_bv 64 (w + 4))] [] 2.
Proof.
  intro X. glance. eapply performs_write; [|ends].
  change (add_vec (n := 64) (Z_to_bv 64 w) (Z_to_bv 64 4) = Z_to_bv 64 (w + 4)). apply add_word.
Qed.
Lemma does_write_return mem s w : w mod 4 = 0 ->
  register_lookup cur_privilege s = Machine -> register_lookup x5 s = Z_to_bv 64 w ->
  Performs mem s (execute write_return) (Retire_Success tt) [put_reg mepc (Z_to_bv 64 w)] [] 4.
Proof. intros D P X. do 3 glance. place ltac:(exact (aligned_word _ D)). ends. Qed.
Lemma does_nothing mem s : Performs mem s (execute do_nothing) (Retire_Success tt) [] [] 0.
Proof. ends. Qed.
Lemma does_timer_address mem s :
  Performs mem s (execute timer_address) (Retire_Success tt) [put_reg x5 (Z_to_bv 64 final_deadline)] [] 1.
Proof. place ltac:(apply bv_eq; reflexivity). ends. Qed.
Lemma bit_is_zero (x : bv 1) : neq_vec (n := 1) x ('b"0") = false -> x = Z_to_bv 1 0.
Proof.
  pose proof (bv_unsigned_in_range _ x) as R. change (bv_modulus 1) with 2 in R.
  rewrite <- (Z_to_bv_bv_unsigned _ x) at 1. assert (bv_unsigned x = 0 \/ bv_unsigned x = 1) as [E | E] by lia;
    rewrite E.
  - intros _. apply bv_eq. exact E.
  - intro N. vm_compute in N. discriminate N.
Qed.
(* A jump to an aligned address passes both tests of its low bits. *)
Lemma jump_performs mem s a t : InRam a -> t = Z_to_bv 64 a ->
  Performs mem s (jump_to t) (Retire_Success tt) [put_reg nextPC (Z_to_bv 64 a)] [] 1.
Proof.
  intros R ->. assert (forall i, i = 0 \/ i = 1 -> access_vec_dec (a := 64) (Z_to_bv 64 a) i = Z_to_bv 1 0) as Z
    by (intros i I; apply bit_is_zero, low_bit; assumption).
  unfold jump_to. rewrite (Z 0), (Z 1) by auto. place ltac:(reflexivity). ends.
Qed.
Lemma does_branch mem s a (taken : bool) : InRam (a + 24) -> register_lookup PC s = Z_to_bv 64 a ->
  register_lookup x5 s = Z_to_bv 64 (if taken then timer_cause else 8) ->
  Performs mem s (execute if_interrupt) (Retire_Success tt)
    (if taken then [put_reg nextPC (Z_to_bv 64 (a + 24))] else []) [] (if taken then 3 else 1).
Proof.
  intros R P X. destruct taken; glance; [glance | ends]. exact (jump_performs mem s _ _ R (add_word a 24)).
Qed.
Lemma does_jump mem s a o : In o [0; 4; 12] -> InRam (a + o) -> register_lookup PC s = Z_to_bv 64 a ->
  Performs mem s (execute (jump_by o)) (Retire_Success tt) [put_reg nextPC (Z_to_bv 64 (a + o))] [] 3.
Proof.
  intros I R P. cbn [In] in I. repeat destruct I as [<- | I]; try contradiction; do 2 glance;
    match type of R with InRam ?u => lazymatch goal with |- context [jump_to ?t] =>
      replace t with (Z_to_bv 64 u) by (symmetry; exact (add_word a _)) end end.
  all: exact (performs_bind _ _ _ _ _ _ _ _ _ _ _ _ (jump_performs mem s _ _ R eq_refl) (performs_done _ _ _ _
    eq_refl)).
Qed.

(* Trap entry for the ECALL, from User with mstatus.MIE clear. *)
Definition call_saves (old pc : bv 64) := save_writes EcallCase old pc false false false false.
Lemma user_traps s mpie v : Hart s -> register_lookup cur_privilege s = User ->
  register_lookup mstatus s = status mpie false false false -> register_lookup mtvec s = Z_to_bv 64 v ->
  v mod 4 = 0 -> Word v -> Trappable s false mpie false false false.
Proof. intros [] P S V D W. constructor; [assumption .. |]. rewrite V, word_value by exact W. exact D. Qed.
Lemma call_delivered mem s pc v mpie w :
  Hart s -> register_lookup cur_privilege s = User -> register_lookup mstatus s = status mpie false false false ->
  register_lookup mtvec s = Z_to_bv 64 v -> v mod 4 = 0 -> Word v ->
  Serves mem s (after_active (Step_Execute (Trap (User, case_context EcallCase false, pc), w))) false
    (call_saves (register_lookup mcause s) pc ++
      [put_reg nextPC (Z_to_bv 64 v); put_reg PC (Z_to_bv 64 v); put_reg written_event_index None]) [] 38.
Proof.
  intros H P S V D W. pose proof (user_traps s mpie v H P S V D W) as T.
  pose proof (handler_saves EcallCase false mpie false false false mem s pc T) as K%performs_serves.
  rewrite V in K. cbn [destination] in K. fold (call_saves (register_lookup mcause s) pc) in K. destruct H.
  eapply serves_as; [lazymatch goal with |- Serves _ _ ?t _ _ _ _ =>
    let u := eval lazy head beta iota zeta delta -[exception_handler] in t in
    lazymatch goal with |- @Serves ?A ?m ?s _ ?x ?w ?b ?n => change (@Serves A m s u x w b n) end end;
    within K | reflexivity ..].
  unfold call_saves, save_writes. cbn [updated List.fold_left].
  eapply (serves_write _ _ (R_bitvector_64 nextPC)); [reflexivity |].
  do 2 (eapply serves_read; [through_writes |]).
  eapply (serves_write _ _ (R_bitvector_64 PC)); [reflexivity |]. eapply serves_read; [through_writes |].
  eapply serves_write; [reflexivity |]. eapply serves_read; [through_writes |].
  apply performs_serves, performs_done. reflexivity.
Qed.

Print Assumptions save_x5_encodes.
Print Assumptions read_cause_encodes.
Print Assumptions if_interrupt_encodes.
Print Assumptions read_return_encodes.
Print Assumptions step_return_encodes.
Print Assumptions write_return_encodes.
Print Assumptions do_nothing_encodes.
Print Assumptions jump_over_encodes.
Print Assumptions jump_early_encodes.
Print Assumptions stay_encodes.
Print Assumptions timer_address_encodes.
Print Assumptions move_deadline_encodes.
Print Assumptions restore_x5_encodes.
Print Assumptions range_start.
Print Assumptions device_unmatched.
Print Assumptions device_open.
Print Assumptions moves_deadline.
Print Assumptions does_save_x5.
Print Assumptions does_read_cause.
Print Assumptions does_restore_x5.
Print Assumptions does_read_return.
Print Assumptions does_step_return.
Print Assumptions does_write_return.
Print Assumptions does_nothing.
Print Assumptions does_timer_address.
Print Assumptions bit_is_zero.
Print Assumptions jump_performs.
Print Assumptions does_branch.
Print Assumptions does_jump.
Print Assumptions user_traps.
Print Assumptions call_delivered.
