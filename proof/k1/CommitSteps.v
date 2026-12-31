(* K1.11. Count completed calls, including calls that trap before executing an instruction. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K1 Require Import Masked Routine.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Fixpoint commit_after mem (clock : Z -> list update) i s n : option regstate :=
  match n with
  | O => Some s
  | S k => match serve_run mem (updated (clock i) s) (try_step i false) with
    | Some (false, t, _) => commit_after mem clock (i + 1) t k
    | _ => None end
  end.
Lemma follows_after : forall mem clock i s calls a t,
  Follows mem clock i s calls a t -> commit_after mem clock i s (length calls) = Some t.
Proof.
  intros mem clock i s calls. revert i s.
  induction calls as [|[[a w] ws] more IH]; intros i s v t.
  - intros [_ ->]. reflexivity.
  - intros (_ & us & n & (es & X & _) & _ & _ & F).
    cbn [length commit_after]. rewrite X. apply IH with v. exact F.
Qed.

(* A retiring instruction and a fetch fault share the same start of try_step. *)
Lemma commit_active mem s a i c : Masked s a -> clocked c ->
  exists o, Masked o a /\ frame s o bookkept /\
  forall ws bs n, Serves mem o (Defs.bind (run_hart_active i) after_active) false ws bs n ->
    exists es, serve_run mem (updated c s) (try_step i false) = Some (false,updated ws o,es) /\
      buses es = bs /\ filter of_pmp (writes es) = filter of_pmp ws.
Proof.
  intros M C. set (z := updated c s).
  assert (F : frame s z [R_bitvector_64 mcycle; R_bitvector_64 mtime]).
  { intros r J. apply updated_elsewhere. intros K. destruct (C _ K) as [->| ->]; apply J; cbn; tauto. }
  assert (Z : Masked z a).
  { apply (masked_kept s z a); [exact M | | rewrite F by (cbn; intuition discriminate); exact (masked_pc _ _ M)].
    intros r J. apply F. intros [<-|[<-|[]]]; apply J; cbn; tauto. }
  destruct (samples_timer mem z) as (v & m & T & _).
  destruct (counts_or_not (updated [put_reg mip v] z)) as [b B].
  destruct (result_serves mem _ _ _ B) as [d I].
  set (pre := [put_reg mip v; put_reg minstret_increment b]).
  assert (G : frame s (updated pre z) bookkept).
  { intros r J. rewrite updated_elsewhere; [apply F|]; intros [<-|[<-|[]]]; apply J; cbn; tauto. }
  exists (updated pre z). split.
  - apply (masked_kept s _ a); [exact M | |].
    + intros r J. apply G. intro K. apply J, in_or_app. left. exact K.
    + rewrite updated_elsewhere by (cbn; intuition discriminate). exact (masked_pc _ _ Z).
  - split; [exact G|]. intros ws bs n X. destruct Z as [_ P _ H _ _ _ _].
    assert (exists k, Serves mem z (try_step i false) false (pre ++ ws) bs k) as [k [es [Y [W [A _]]]]].
    { eexists. eapply serves_as; [unfold try_step, Defs.bind0; within T; reads_any; within I;
        eapply serves_write; [reflexivity|]; reads_any; exact X | reflexivity ..]. }
    exists es. rewrite updated_app in Y. rewrite W. auto.
Qed.

(* The wrapper can write registers outside touched. Its own writes must preserve Masked before tick_pc. *)
Lemma commit_call : forall mem s a w inst i own target c,
  Masked s a -> InRam a -> Encodes w inst -> read_le32 mem a = w -> may_fetch s a -> clocked c ->
  Masked (updated own s) a ->
  (forall u, frame s u bookkept -> register_lookup PC u = Z_to_bv 64 a ->
    register_lookup nextPC u = Z_to_bv 64 (a + 4) ->
    (exists n, Serves mem u (execute inst) (Retire_Success tt) own [] n) /\
    register_lookup nextPC (updated own u) = Z_to_bv 64 target) ->
  exists t es, serve_run mem (updated c s) (try_step i false) = Some (false, t, es) /\
    buses es = [bus_event a (Z_to_bv 32 w)] /\ filter of_pmp (writes es) = filter of_pmp own /\
    frame (updated own s) t bookkept /\ Masked t target.
Proof.
  intros mem s a w inst i own target c M A E W G C U H.
  destruct (commit_active mem s a i c M C) as (o & Mo & Fo & Done).
  set (inc := put_reg nextPC (Z_to_bv 64 (a + 4))).
  set (u := updated [inc] o).
  assert (Fu : frame s u bookkept).
  { intros r D. unfold u. rewrite updated_elsewhere; [apply Fo; exact D|].
    intros [<- | []]. apply D. cbn. tauto. }
  destruct (H u Fu) as [[d X] T].
  { unfold u. rewrite updated_elsewhere by (cbn; intuition discriminate). exact (masked_pc _ _ Mo). }
  { apply register_lookup_set. }
  pose proof (updated_alike own _ _ _ Fu) as Fz.
  set (z := updated own u) in *.
  assert (Go : may_fetch o a) by (apply (fetch_same s); [apply Fo; cbn; intuition discriminate ..|exact G]).
  destruct (masked_acts mem o a w inst i own [] d Mo A E W Go X) as [j Y].
  destruct (after_retiring mem z inst w) as [k D].
  { rewrite Fz by (cbn; intuition discriminate). exact (masked_active _ _ U). }
  { rewrite Fz by (cbn; intuition discriminate). exact (masked_trigger _ _ U). }
  rewrite T in D.
  set (last := put_reg PC (Z_to_bv 64 target) :: counts_if (register_lookup minstret_increment z) z ++
    [put_reg written_event_index None]) in *.
  destruct (Done _ _ _ (serves_bind _ _ _ after_active _ _ _ _ _ _ _ _ Y D)) as (es & R & B & L).
  rewrite updated_app in R.
  assert (F : frame (updated own s) (updated last z) bookkept).
  { intros r J. rewrite updated_elsewhere; [exact (Fz r J)|].
    unfold last, counts_if. destruct (register_lookup minstret_increment z);
      cbn; intros P; apply J; repeat destruct P as [<-|P]; try contradiction; cbn; tauto. }
  exists (updated last z), es. split; [exact R|]. split; [exact B|]. split.
  - rewrite L, filter_app. unfold last, counts_if. destruct (register_lookup minstret_increment z);
      cbn [filter of_pmp put_reg projT1 List.app inc]; apply app_nil_r.
  - split; [exact F|]. apply (masked_kept _ _ _ target U).
    + intros r J. apply F. intros K. apply J, in_or_app. left. exact K.
    + unfold last, counts_if. destruct (register_lookup minstret_increment z); looked_up.
Qed.

Print Assumptions follows_after.
Print Assumptions commit_active.
Print Assumptions commit_call.
