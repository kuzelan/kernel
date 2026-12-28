From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
Require Import SailStdpp.Base.
From Riscv Require Import rv64d_types rv64d Config.
From K06 Require Import Replies.
From K12 Require Import Table Compare Partition.
Import ListNotations.
Local Open Scope Z_scope.

(* Fixed before the control. The decoder and the table agree on the eight words
   of the load opcode. Only then does the partition hold for every word. *)
Theorem coverage_required : uncovered = [] /\ forall w : mword 32, exists i,
  (vsha (bv_unsigned w) = false -> ext_decode w = returnM i) /\
  (forall mem s, sew_legal s -> exists n, Performs mem s (ext_decode w) i [] [] n) /\
  match classify (bv_unsigned w) with
  | Loads n u => i = load_of w n u
  | Others c => class_of i = Some c
  | Illegal => i = ILLEGAL w \/ bv_unsigned w = 0x10200073 /\ i = SRET tt end.
Proof.
  split.
  - vm_compute. clear. reflexivity.
  - apply decodes. vm_compute. reflexivity.
Qed.

Print Assumptions coverage_required.
Check coverage_required.
