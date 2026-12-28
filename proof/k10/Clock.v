(* K0.10. When the timer interrupt is taken, what taking it writes, and one
   tick of the generated clock. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
From K09 Require Import Loads Access Fault Program.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition timer_only := Z_to_bv 64 0x80.
Local Ltac scan := eapply performs_read; [through_writes |].
(* What is left once every register has been read is a closed computation. *)
Local Ltac answered := lazymatch goal with |- @Performs ?A ?m ?s ?t ?x _ _ _ =>
  replace t with (Ret x : M A) by (vm_compute; reflexivity) end; apply performs_done; reflexivity.
(* Machine code is never interrupted and User only when the timer is pending. *)
Lemma not_delivered mem s machine mpie p :
  register_lookup mie s = timer_only -> register_lookup misa s = Z_to_bv 64 0x8000000000100100 ->
  register_lookup mip s = pending_word p -> register_lookup mstatus s = status mpie false false false ->
  machine = true \/ p = false ->
  Performs mem s (dispatchInterrupt (destination machine)) None [] [] (if machine then 5 else 4).
Proof.
  intros E I P S W. destruct machine, p, mpie; try (destruct W; discriminate); repeat scan; answered.
Qed.
Lemma timer_delivered mem s mpie :
  register_lookup mie s = timer_only -> register_lookup misa s = Z_to_bv 64 0x8000000000100100 ->
  register_lookup mip s = pending_word true -> register_lookup mstatus s = status mpie false false false ->
  Performs mem s (dispatchInterrupt User) (Some (I_M_Timer, Machine)) [] [] 4.
Proof. intros E I P S. repeat scan. answered. Qed.

(* One tick of the generated clock. *)
Definition one_more (w : bv 64) := add_vec_int (a := 64) w 1.
Lemma ticks mem s machine : register_lookup cur_privilege s = destination machine ->
  register_lookup mcountinhibit s = Z_to_bv 32 0 -> register_lookup mcyclecfg s = Z_to_bv 64 0 ->
  Performs mem s (tick_clock tt) tt [put_reg mcycle (one_more (register_lookup mcycle s));
    put_reg mtime (one_more (register_lookup mtime s))] [] 7.
Proof.
  intros P I F. destruct machine; do 4 scan; (eapply performs_write; [reflexivity |]); scan;
    (eapply performs_write; [reflexivity |]); apply performs_done; reflexivity.
Qed.

(* Taking the interrupt instead of an instruction. *)
Definition timer_cause := 0x8000000000000007.
Definition timer_saves (old pc : bv 64) : list update :=
  [put_reg mcause (Z_to_bv 64 (2^63 + bv_unsigned old mod 2^63)); put_reg mcause (Z_to_bv 64 timer_cause);
   put_reg mstatus trapped_status; put_reg mstatus trapped_status; put_reg mstatus trapped_status;
   put_reg mstatus trapped_status; put_reg mstatus trapped_status;
   put_reg mtval (Z_to_bv 64 0); put_reg mtval2 (Z_to_bv 64 0); put_reg mtinst (Z_to_bv 64 0);
   put_reg mepc pc; put_reg cur_privilege Machine].
Lemma interrupt_set (w : bv 64) :
  update_subrange_vec_dec (n := 64) w 63 63 (Z_to_bv 1 1) = Z_to_bv 64 (2^63 + bv_unsigned w mod 2^63).
Proof.
  change (update_subrange_vec_dec (n := 64) w 63 63 (Z_to_bv 1 1)) with
    (bv_concat 64 (bv_extract 64 0 w) (bv_concat 64 (Z_to_bv 1 1) (bv_extract 0 63 w))).
  pose proof (bv_unsigned_in_range _ (bv_extract 64 0 w)) as Z0. change (bv_modulus 0) with 1 in Z0.
  apply bv_eq. rewrite concat_sum by reflexivity. replace (bv_unsigned (bv_extract 64 0 w)) with 0 by lia.
  rewrite concat_sum by reflexivity. change (bv_unsigned (Z_to_bv 1 1)) with 1.
  rewrite bv_extract_unsigned, Z_to_bv_unsigned. change (Z.of_N 0) with 0. rewrite Z.shiftr_0_r. unfold bv_wrap.
  change (bv_modulus 63) with (2^63). change (bv_modulus 64) with (2^64). change (Z.of_N 63) with 63.
  change (2^63) with 9223372036854775808. change (2^64) with 18446744073709551616.
  Z.to_euclidean_division_equations; lia.
Qed.
Lemma timer_code (w : bv 64) :
  update_subrange_vec_dec (n := 64) (Z_to_bv 64 (2^63 + bv_unsigned w mod 2^63)) 62 0
    (zero_extend' (n := 6) 63 (Z_to_bv 6 7)) = Z_to_bv 64 timer_cause.
Proof.
  set (v := Z_to_bv 64 _).
  assert (9223372036854775808 <= bv_unsigned v < 18446744073709551616) as V.
  { subst v. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with 18446744073709551616.
    change (2^63) with 9223372036854775808. Z.to_euclidean_division_equations; lia. }
  change (update_subrange_vec_dec (n := 64) v 62 0 (zero_extend' (n := 6) 63 (Z_to_bv 6 7))) with
    (bv_concat 64 (bv_extract 63 1 v) (bv_concat 63 (Z_to_bv 63 7) (bv_extract 0 0 v))).
  apply bv_eq. rewrite !concat_sum by reflexivity. rewrite !bv_extract_unsigned, Z.shiftr_div_pow2 by discriminate.
  unfold bv_wrap. change (bv_modulus 1) with 2. change (bv_modulus 0) with 1. rewrite Z.mod_1_r.
  change (2 ^ Z.of_N 63) with 9223372036854775808. change (2 ^ Z.of_N 0) with 1.
  change (bv_unsigned (Z_to_bv 63 7)) with 7. change (bv_unsigned (Z_to_bv 64 timer_cause)) with 9223372036854775815.
  Z.to_euclidean_division_equations; lia.
Qed.

Local Ltac put_status mpie := eapply performs_write; [destruct mpie; apply bv_eq; reflexivity |].
Lemma interrupt_saves mem s pc v mpie :
  Hart s -> register_lookup cur_privilege s = User -> register_lookup mstatus s = status mpie false false false ->
  register_lookup mtvec s = Z_to_bv 64 v -> v mod 4 = 0 ->
  Performs mem s (trap_handler Machine (Interrupt I_M_Timer) pc) (Z_to_bv 64 v)
    (timer_saves (register_lookup mcause s) pc) [] 29.
Proof.
  intros [? ? ? ? ? ? ? ? ? ? ? ? ? ?] P S V D.
  repeat scan. eapply performs_write; [apply interrupt_set |]. scan.
  eapply performs_write; [etransitivity; [apply timer_code | reflexivity] |].
  do 2 scan. put_status mpie. scan. put_status mpie. do 2 (do 2 scan; put_status mpie). scan. put_status mpie.
  do 5 (eapply performs_write; [first [reflexivity | apply bv_eq; reflexivity] |]).
  repeat scan.
  rewrite direct_vector; [apply performs_done; reflexivity |].
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with 18446744073709551616.
  Z.to_euclidean_division_equations; lia.
Qed.
Local Ltac to_entry t := eval lazy head beta iota zeta delta -[trap_handler] in t.
Definition timer_writes s v : list update :=
  timer_saves (register_lookup mcause s) (register_lookup PC s) ++
  [put_reg nextPC (Z_to_bv 64 v); put_reg PC (Z_to_bv 64 v); put_reg written_event_index None].
Lemma interrupts mem s a v index old :
  Poised s a false true -> register_lookup mip s = pending_word old -> due s = true ->
  register_lookup mie s = timer_only -> register_lookup mtvec s = Z_to_bv 64 v -> v mod 4 = 0 ->
  Called mem index s {| turn_result := Step_Pending_Interrupt (I_M_Timer, Machine);
    turn_writes := samples s ++ timer_writes s v; turn_buses := []; turn_count := if old then 55 else 57 |}.
Proof.
  intros S P Q E V D.
  destruct (opens_at mem s a false true old index S P) as (es & O & W & B & M).
  set (r := updated (samples s) s) in *.
  assert (Poised r a false true) as [H X Y Z]
    by (destruct S as [[] ? ? ?]; constructor; [constructor |..]; unfold r, samples; through_writes).
  assert (register_lookup mcause s = register_lookup mcause r /\ register_lookup PC s = register_lookup PC r)
    as [C1 C2] by (split; unfold r, samples; symmetry; through_writes).
  assert (register_lookup mip r = pending_word true) as P' by (unfold r, samples; rewrite Q; through_writes).
  assert (register_lookup mie r = timer_only /\ register_lookup mtvec r = Z_to_bv 64 v) as [E' V']
    by (split; unfold r, samples; through_writes).
  pose proof (timer_delivered mem r true E' (isa_word _ H) P' Z) as T%performs_serves.
  pose proof (interrupt_saves mem r (register_lookup PC r) v true H Y Z V' D) as U%performs_serves.
  exists es, [], (timer_writes s v). do 2 eexists. split; [split; [exact O | split; assumption] |].
  destruct H. cbn [destination] in *.
  split; [|split; [|split; [reflexivity | cbn [turn_count]; rewrite M, Q]]].
  - eapply serves_as; [do 2 (eapply serves_read; [eassumption |]); within T; apply performs_serves, performs_done;
      reflexivity | reflexivity ..].
  - change (updated [] (updated (samples s) s)) with r. unfold timer_writes. rewrite C1, C2.
    eapply serves_as; [eapply serves_read; [reflexivity |]; cbn [turn_result]; head_as to_entry;
      within U | reflexivity ..].
    eapply (serves_write _ _ (R_bitvector_64 nextPC)); [reflexivity |].
    unfold timer_saves; cbn [updated List.fold_left]. do 2 (eapply serves_read; [through_writes |]).
    eapply (serves_write _ _ (R_bitvector_64 PC)); [reflexivity |]. eapply serves_read; [through_writes |].
    eapply serves_write; [reflexivity |]. eapply serves_read; [through_writes |].
    apply performs_serves, performs_done. reflexivity.
  - destruct old; cbn; reflexivity.
Qed.

Print Assumptions not_delivered.
Print Assumptions timer_delivered.
Print Assumptions ticks.
Print Assumptions interrupt_set.
Print Assumptions timer_code.
Print Assumptions interrupt_saves.
Print Assumptions interrupts.
