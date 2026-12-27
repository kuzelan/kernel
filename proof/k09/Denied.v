From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Program Window.
Import ListNotations.
Local Open Scope Z_scope.

(* Fixed before the control. The run exists for every input to either linked
   file. The loaded words, the PC and x10 are read from its result. *)
Theorem denied_load_required : forall b f, In (b, f) linked_loads -> forall v p mem, Backs b f mem ->
  exists t es, serve_run mem (start_off b v p) (calls 0 11) = Some (List.repeat false 11, t, es) /\
  load_data es = [] /\ bv_unsigned (register_lookup PC t) - b = 36 /\
  register_lookup x10 t = register_lookup x10 (start_off b v p).
Proof.
  intros b f I v p mem P. destruct (linked_load b f v p mem I P) as (t & es & E & L & S & X).
  exists t, es. split; [exact E |]. rewrite L, S, X. unfold file_loads, file_stop, file_x10.
  destruct I as [I | [I | []]]; injection I as <- <-.
  all: split; [clear; vm_compute; reflexivity |].
  all: split; vm_compute; reflexivity.
Qed.

Theorem linked_word_denies : forall b f, In (b, f) linked_loads -> word_of f 16 = 0x01c00313.
Proof.
  intros b f [I | [I | []]]; injection I as <- <-.
  all: clear; vm_compute; reflexivity.
Qed.

Print Assumptions denied_load_required.
Print Assumptions linked_word_denies.
Check denied_load_required.
Check linked_word_denies.
