From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture.
From K06 Require Import Replies Trap.
Local Open Scope Z_scope.

(* Fixed before the control. The run exists for every input. The cause is
   read from its result, never from the predicted state. *)
Theorem ecall_cause_required : forall v p mem, Placed mem -> exists t es,
  exec mem (profile_regs false v p) three_calls = Some (false, false, false, t, es) /\
  bv_unsigned (register_lookup mcause t) = 8.
Proof.
  intros v p mem P. destruct (linked_entry v p mem P) as (t & es & E & C).
  exists t, es. split; [exact E |]. rewrite C. clear.
  vm_compute. reflexivity.
Qed.

Theorem linked_word_is_ecall : linked_word = 0x00000073.
Proof.
  vm_compute. reflexivity.
Qed.

Print Assumptions ecall_cause_required.
Print Assumptions linked_word_is_ecall.
Check ecall_cause_required.
Check linked_word_is_ecall.
