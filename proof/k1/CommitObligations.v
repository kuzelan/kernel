(* K1.12. What the stage claims about the checked switch interface, in full. The recheck in one file proves these
   three again. The definitions that they use are in the files named below. *)
From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
Require Import SailStdpp.Base.
From Riscv Require Import rv64d_types rv64d.
From K05 Require Import Effects.
From K06 Require Import Replies.
From K07 Require Import Steps.
From K09 Require Import Loads.
From K11 Require Import Shared.
From K1 Require Import Masked Unlocked.
From K1 Require Import CommitSteps MachineException DeniedFetch Containment CommitStart Commit Histories.
Import ListNotations.
Local Open Scope Z_scope.

(* An exception or a denied fetch leads to stop, and a failed comparison to one of the two loops. From there on the
   hart stays at these two places. *)
Theorem containment_required : forall mem s b, commit_guard mem s b ->
  (Contained mem s b -> commit_stays mem s b) /\
  (forall a e, Masked s a -> exists t, commit_inject mem s e = Some t /\
    Contained mem t b /\ Masked t (b + 84) /\ commit_kept s t) /\
  forall clock i, (forall j, clocked (clock j)) ->
    (forall a, Masked s a -> InRam a -> fetch_denied s a ->
      exists t es, serve_run mem (updated (clock i) s) (try_step i false) = Some (false,t,es) /\
        buses es = [] /\ Contained mem t b /\ Masked t (b + 84) /\ commit_kept s t) /\
    forall o, Masked s (b + o) -> commit_branch mem s b o ->
      exists t, commit_after mem clock i s 1 = Some t /\ Contained mem t b /\ commit_kept s t.
Proof.
  intros mem s b G. split; [exact (contained_stays mem s b) |].
  split; [intros a e; exact (contained_exception mem s b a e G) |].
  intros clock i C. exact (conj (contained_denial mem s b clock i G C) (contained_branch mem s b clock i G C)).
Qed.

(* One switch, at every boundary and at its end. *)
Theorem switch_required : forall f L mem clock i s b ra x,
  Fits f L -> commit_entry L mem s b ra x -> unlocked s -> (forall j, clocked (clock j)) ->
  commit_until L mem clock i s b x (commit_count x) /\
  exists t, commit_after mem clock i s (commit_count x) = Some t /\
    match commit_role x with
    | Some r => Masked t ra /\ commit_window_ok L r x t
    | None => Contained mem t b /\ Masked t (b + 84) /\ commit_pmp s t /\ register_lookup mscratch t = Z_to_bv 64 0
    end.
Proof. exact commit_switch. Qed.

(* Any finite list of switches. *)
Theorem histories_required : forall f L prev qs, Fits f L -> unlocked prev ->
  Forall commit_boundary qs -> commit_history L prev qs.
Proof. exact commit_histories. Qed.

Print Assumptions containment_required.
Print Assumptions switch_required.
Print Assumptions histories_required.
Check containment_required.
Check switch_required.
Check histories_required.
