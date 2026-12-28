From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Program Window.
From K10 Require Import Clock Handler Track Pace Timer Runs.
Import ListNotations.
Local Open Scope Z_scope.

(* Fixed before the controls. The run exists for every admissible input to
   either linked file, and the traps are counted in its writes. *)
Theorem one_call_required : forall b f, In (b, f) linked_timers -> forall v p d mem k,
  Backs b f mem -> 1 <= d < final_deadline -> (k <= 14)%nat -> exists t es,
  serve_run mem (start_armed b v p d) (paced (arrival k) 0 22) = Some (List.repeat false 22, t, es) /\
  times 8 (traps_in (Z_to_bv 64 d) (writes es)) = 1%nat.
Proof.
  intros b f I v p d mem k P D K. destruct (linked_traps b f mem v p d k I P D K) as (t & es & E & N).
  exists t, es. split; [exact E |]. rewrite (N 8). transitivity (nth k (List.repeat 1%nat 15) 0%nat).
  - f_equal. clear - I. destruct I as [I | [I | []]]; injection I as <- <-.
    all: clear; vm_compute; reflexivity.
  - apply nth_repeat_lt. exact (le_n_S _ _ K).
Qed.

Theorem one_delivery_required : forall b f, In (b, f) linked_timers -> forall v p d mem k,
  Backs b f mem -> 1 <= d < final_deadline -> (k <= 14)%nat -> exists t es,
  serve_run mem (start_armed b v p d) (paced (arrival k) 0 22) = Some (List.repeat false 22, t, es) /\
  times timer_cause (traps_in (Z_to_bv 64 d) (writes es)) = 1%nat.
Proof.
  intros b f I v p d mem k P D K. destruct (linked_traps b f mem v p d k I P D K) as (t & es & E & N).
  exists t, es. split; [exact E |]. rewrite (N timer_cause). transitivity (nth k (List.repeat 1%nat 15) 0%nat).
  - f_equal. clear - I. destruct I as [I | [I | []]]; injection I as <- <-.
    all: clear; vm_compute; reflexivity.
  - apply nth_repeat_lt. exact (le_n_S _ _ K).
Qed.

(* Both files are the normal program, so linked_timer gives OneInterrupt. *)
Theorem linked_words_normal : forall b f, In (b, f) linked_timers ->
  word_of f 24 = 0x34129073 /\ word_of f 32 = 0x00c0006f /\ timer_case f = Some NormalCase.
Proof.
  intros b f [I | [I | []]]; injection I as <- <-.
  all: clear; repeat split; vm_compute; reflexivity.
Qed.

Print Assumptions one_call_required.
Print Assumptions one_delivery_required.
Print Assumptions linked_words_normal.
Check one_call_required.
Check one_delivery_required.
Check linked_words_normal.
