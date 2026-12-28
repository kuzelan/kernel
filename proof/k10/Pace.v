(* K0.10. The step-to-tick rule and the calls that it paces. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
From K09 Require Import Loads Access Fault Program.
From K10 Require Import Clock Handler Track.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* This follows the body of the generated loop: one generated tick after every
   plat_insns_per_tick calls. Here c counts the calls since the last tick. *)
Definition tick_due c := c =? plat_insns_per_tick.
Definition next_count c := if tick_due c then 1 else c + 1.
Fixpoint paced c i n : M (list bool) :=
  match n with
  | O => returnM []
  | S m => Defs.bind (if tick_due c then tick_clock tt else returnM tt) (fun _ =>
      Defs.bind (try_step i false) (fun r =>
      Defs.bind (paced (next_count c) (i + 1) m) (fun rest => returnM (r :: rest))))
  end.
(* Without a tick these are K0.7's calls. *)
Lemma paced_calls n : forall c i, c + Z.of_nat n <= plat_insns_per_tick -> paced c i n = calls i n.
Proof.
  induction n as [|n IH]; intros c i L; [reflexivity |]. cbn [paced calls]. unfold next_count, tick_due.
  rewrite (proj2 (Z.eqb_neq _ _)) by lia. rewrite IH by lia. reflexivity.
Qed.

Definition clock_writes c s : list update := if tick_due c then
  [put_reg mcycle (one_more (register_lookup mcycle s)); put_reg mtime (one_more (register_lookup mtime s))] else [].
Fixpoint Paces mem c i s ts : Prop :=
  match ts with
  | [] => True
  | t :: rest => let r := updated (clock_writes c s) s in
      (tick_due c = true -> Performs mem s (tick_clock tt) tt (clock_writes c s) [] 7) /\
      Called mem i r t /\ Paces mem (next_count c) (i + 1) (updated (turn_writes t) r) rest
  end.
Fixpoint paced_writes c s ts : list update :=
  match ts with
  | [] => []
  | t :: rest => let r := updated (clock_writes c s) s in
      clock_writes c s ++ turn_writes t ++ paced_writes (next_count c) (updated (turn_writes t) r) rest
  end.
Fixpoint paced_count c ts : nat :=
  match ts with
  | [] => 0
  | t :: rest => (if tick_due c then 7 else 0) + turn_count t + paced_count (next_count c) rest
  end.
Lemma paces_serve mem ts : forall c i s, Paces mem c i s ts ->
  Serves mem s (paced c i (List.length ts)) (map (fun _ => false) ts)
    (paced_writes c s ts) (List.concat (map turn_buses ts)) (paced_count c ts).
Proof.
  induction ts as [|t rest IH]; intros c i s H; [apply performs_serves, performs_done; reflexivity |].
  destruct H as (T & H & R).
  assert (Serves mem s (if tick_due c then tick_clock tt else returnM tt) tt (clock_writes c s) []
    (if tick_due c then 7 else 0)) as K.
  { destruct (tick_due c) eqn:D; [apply performs_serves; exact (T eq_refl) |]. unfold clock_writes. rewrite D.
    apply performs_serves, performs_done. reflexivity. }
  eapply serves_as.
  - refine (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ K (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ (called_serves _ _ _ _ H)
      (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ (IH _ _ _ R) _))). apply performs_serves, performs_done. reflexivity.
  - reflexivity.
  - cbn [paced_writes]. rewrite List.app_nil_r. reflexivity.
  - rewrite List.app_nil_r. reflexivity.
  - cbn [paced_count]. lia.
Qed.

(* The same on views. An event is recorded with the view that it finds. *)
Definition tick_view c w := if tick_due c then with_tick w else w.
Fixpoint follow case c w n : list (View * Event) :=
  match n with
  | O => []
  | S m => if tick_due c && ticked w then [] else
      match happens case (tick_view c w) with
      | Some e => (tick_view c w, e) :: follow case (next_count c) (after_event (tick_view c w) e) m
      | None => []
      end
  end.
Definition left_by w (l : list (View * Event)) := List.fold_left (fun _ x => after_event (fst x) (snd x)) l w.
Definition turns_for b s0 (l : list (View * Event)) := map (fun x => turn_of b s0 (fst x) (snd x)) l.

Lemma tick_moves b d w s0 s mem c : Ground b d s0 -> Tracked b d w s0 s -> (tick_due c = true -> ticked w = false) ->
  (tick_due c = true -> Performs mem s (tick_clock tt) tt (clock_writes c s) [] 7) /\
  Tracked b d (tick_view c w) s0 (updated (clock_writes c s) s).
Proof.
  intros G T N. unfold clock_writes, tick_view. destruct (tick_due c); [|split; [discriminate | exact T]].
  specialize (N eq_refl). destruct (tracked_ground b d w s0 s G T) as ([H _ P _] & _ & _ & _ & C & _). split.
  - intros _. exact (ticks mem s _ P (count_open _ H) C).
  - pose proof (ground_deadline _ _ _ G) as D. destruct T as [Pc Mode St Vals De Ti Cy Pe Co Re].
    rewrite N in Ti, Cy.
    assert (one_more (register_lookup mtime s) = Z_to_bv 64 d) as E.
    { rewrite Ti. unfold one_more, add_vec_int.
      change (add_vec (n := 64) ?x (mword_of_int 1)) with (bv_add x (Z_to_bv 64 1)).
      apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned, bv_wrap_add_idemp. f_equal. lia. }
    constructor; cbn [with_tick spot low holds moved ticked pends retirements]; try through_writes.
    + intro sl. rewrite <- (Vals sl). destruct sl; through_writes.
    + rewrite <- Cy. through_writes.
    + apply frame_later; [exact Re | intros r J; listed J].
Qed.

Theorem follows b case d mem s0 : Allowed b -> TimerWords b case mem -> Ground b d s0 -> forall n c i w s,
  Tracked b d w s0 s -> (ticked w = true -> d < final_deadline) ->
  (d = final_deadline -> c + Z.of_nat n <= plat_insns_per_tick) ->
  let l := follow case c w n in
  Paces mem c i s (turns_for b s0 l) /\
  forall m, Tracked b d (left_by w (firstn m l)) s0 (updated (paced_writes c s (turns_for b s0 (firstn m l))) s).
Proof.
  intros A L G. induction n as [|n IH]; intros c i w s T O N l; subst l; cbn [follow].
  { split; [exact Logic.I | intro m; rewrite firstn_nil; exact T]. }
  destruct (tick_due c && ticked w) eqn:Tw.
  { split; [exact Logic.I | intro m; rewrite firstn_nil; exact T]. }
  destruct (tick_moves b d w s0 s mem c G T) as [K T'].
  { intro D. rewrite D in Tw. exact Tw. }
  destruct (happens case (tick_view c w)) as [e|] eqn:H.
  2: { split; [exact Logic.I | intro m; rewrite firstn_nil; exact T]. }
  assert (ticked (tick_view c w) = true -> d < final_deadline) as O'.
  { unfold tick_view. destruct (tick_due c) eqn:D; [|exact O]. intros _. pose proof (ground_deadline _ _ _ G).
    apply Z.eqb_eq in D. destruct (Z.eq_dec d final_deadline) as [E | E]; [specialize (N E); lia | lia]. }
  pose proof (one_call b case d _ s0 _ mem e i A L G T' O' H) as C.
  pose proof (view_moves b case d _ s0 _ e T' H) as V.
  specialize (IH (next_count c) (i + 1) _ _ V).
  assert (ticked (after_event (tick_view c w) e) = ticked (tick_view c w)) as Same by (exact (event_clock case _ e H)).
  rewrite Same in IH. specialize (IH O').
  assert (d = final_deadline -> next_count c + Z.of_nat n <= plat_insns_per_tick) as N'.
  { intro E. specialize (N E). unfold next_count, tick_due. rewrite (proj2 (Z.eqb_neq _ _)) by lia. lia. }
  destruct (IH N') as [R B]. split; [split; [exact K | split; [exact C | exact R]] |].
  intros [|m]; [exact T |]. cbn [firstn turns_for map paced_writes left_by List.fold_left fst snd].
  rewrite !updated_app. exact (B m).
Qed.

Print Assumptions paced_calls.
Print Assumptions paces_serve.
Print Assumptions tick_moves.
Print Assumptions follows.
