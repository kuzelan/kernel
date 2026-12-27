From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
Import ListNotations.
Local Open Scope Z_scope.

(* Fixed before the control. The run exists for every input to either linked
   file. The PC is read from its result, never from the predicted state. *)
Theorem resumed_pc_required : forall b f, In (b, f) linked -> forall v p mem, Holds b f mem ->
  exists t es, exec mem (start b v p) (calls 0 8) = Some (List.repeat false 8, t, es) /\
  bv_unsigned (register_lookup PC t) - b = 4104.
Proof.
  intros b f I v p mem P. destruct (linked_resume b f v p mem I P) as (t & es & E & R).
  exists t, es. split; [exact E |]. rewrite R. clear - I. destruct I as [I | [I | []]]; injection I as <- <-.
  all: clear; vm_compute; reflexivity.
Qed.

Theorem linked_word_advances : forall b f, In (b, f) linked -> word_at f 8 = 0x00450513.
Proof.
  intros b f [I | [I | []]]; injection I as <- <-.
  all: clear; vm_compute; reflexivity.
Qed.

Print Assumptions resumed_pc_required.
Print Assumptions linked_word_advances.
Check resumed_pc_required.
Check linked_word_advances.
