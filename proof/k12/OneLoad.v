(* K0.12. One call of the generated step that fetches and executes a load. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Fault Program.
From K12 Require Import Table Compare Partition Supply Split Guard Assembled Parts Registers Execute.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The operands of a load word, and the instruction it stands for. *)
Definition source w := field w 19 15.
Definition dest w := field w 11 7.
Definition offset w := field w 31 20.
Definition load_inst w n u := LOAD (Z_to_bv 12 (offset w), numbered (source w), numbered (dest w), u, n).
Lemma field_range w hi lo : lo <= hi -> 0 <= field w hi lo < 2^(hi - lo + 1).
Proof. intro L. apply Z.mod_pos_bound, Z.pow_pos_nonneg; lia. Qed.
Lemma field_word (w : bv 32) l n : bv_extract l n w = Z_to_bv n (field (uns w) (Z.of_N l + Z.of_N n - 1) (Z.of_N l)).
Proof.
  apply bv_eq. rewrite field_bits, Z_to_bv_small; [reflexivity |]. unfold bv_modulus, field.
  replace (Z.of_N l + Z.of_N n - 1 - Z.of_N l + 1) with (Z.of_N n) by lia. apply Z.mod_pos_bound, Z.pow_pos_nonneg; lia.
Qed.
Lemma load_encodes mem p n u : let w := read_le32 mem p in classify w = Loads n u -> Encodes w (load_inst w n u).
Proof.
  intros w C. assert (uns (Z_to_bv 32 w) = w) as U.
  { apply Z_to_bv_small. unfold w. rewrite <- word_bytes. exact (read_le_range mem p 4). }
  constructor.
  - pose proof (assembled mem p 4 ltac:(in_list)) as E. pose proof (joined mem p 1 4 0 ltac:(in_list) ltac:(lia)) as J.
    unfold w. rewrite <- word_bytes. unfold received. unfold read_value in E, J. rewrite Z.add_0_r in J.
    etransitivity; [|exact J]. rewrite <- E. f_equal.
  - apply load_facts in C as [_ O]. unfold isRVC.
    lazymatch goal with |- context [@eq_vec ?n ?x ?y] => assert (@eq_vec n x y = true) as Q; [|rewrite Q;
      reflexivity] end. etransitivity; [apply same_bits |]. apply Z.eqb_eq.
    transitivity (bv_unsigned (bv_extract 0 2 (bv_extract 0 16 (Z_to_bv 32 w)))); [reflexivity |].
    rewrite !bv_extract_unsigned, U. change (Z.of_N 0) with 0. rewrite !Z.shiftr_0_r. unfold bv_wrap, field in *.
    change (bv_modulus 2) with 4. change (bv_modulus 16) with 65536. change (bv_unsigned ('b"11")) with 3.
    change (2^(6 - 0 + 1)) with 128 in O. change (2^0) with 1 in O. clear - O. Z.to_euclidean_division_equations; lia.
  - rewrite (decodes_load (Z_to_bv 32 w) n u) by (rewrite U; exact C). f_equal.
    unfold load_of, load_inst, numbered, source, dest, offset.
    transitivity (LOAD (bv_extract 20 12 (Z_to_bv 32 w), Regidx (bv_extract 15 5 (Z_to_bv 32 w)),
      Regidx (bv_extract 7 5 (Z_to_bv 32 w)), u, n)); [reflexivity |].
    rewrite !field_word, U. reflexivity.
Qed.
Lemma load_ranges w : 0 <= source w < 32 /\ 0 <= dest w < 32 /\ 0 <= offset w < 4096.
Proof. split; [|split]; apply field_range; lia. Qed.

(* One call from User with the timer sampled and no interrupt enabled. *)
Record UserStart b t p mpie old s : Prop := {
  start_poised : Poised s p false mpie;
  start_slots : Guarded 0x1d (slot0 b) s;
  start_vector : register_lookup mtvec s = Z_to_bv 64 t;
  start_enables : register_lookup mie s = Z_to_bv 64 0;
  start_pending : register_lookup mip s = pending_word old
}.
(* One complete call: its only execution, the result r of its active step, and
   the state and the effects it leaves. *)
Definition Finishes mem index s r v es : Prop :=
  Supplied mem s (try_step index false) false v es /\
  exists first middle last u, es = first ++ middle ++ last /\
    Prefix mem s (try_step index false) first (opened s) (Defs.bind (run_hart_active index) after_active) /\
    supply_run mem (opened s) (run_hart_active index) = Some (r, u, middle) /\
    supply_run mem u (after_active r) = Some (false, v, last).
Definition LoadCalled mem index s r ws bs n : Prop := exists es,
  Finishes mem index s r (updated ws s) es /\ writes es = ws /\ buses es = bs /\ List.length es = n.
Lemma call_finishes mem index s r es own bs k last j :
  Prefix mem s (try_step index false) es (opened s) (Defs.bind (run_hart_active index) after_active) ->
  writes es = samples s -> buses es = [] ->
  Does mem (opened s) (run_hart_active index) r own bs k -> Does mem (updated own (opened s)) (after_active r)
    false last [] j ->
  LoadCalled mem index s r (samples s ++ own ++ last) bs (List.length es + (k + j)).
Proof.
  intros P W B (fs & F & <- & <- & <-) (gs & G & <- & G' & <-). exists (es ++ fs ++ gs). split; [split |].
  - apply supply_complete, (run_after _ _ _ _ _ _ _ _ _ P). rewrite !updated_app.
    refine (run_in (fun m => Defs.bind m after_active) _ _ _ _ _ _ _ _ _ _ F G).
    intros ? e ?. destruct e; intros []; reflexivity.
  - exists es, fs, gs, (updated (writes fs) (opened s)). split; [reflexivity |]. split; [exact P |]. split; [exact F |].
    rewrite !updated_app. exact G.
  - rewrite !writes_app, !buses_app, !List.length_app, W, B, G', List.app_nil_r. repeat split; reflexivity.
Qed.
Local Ltac to_active t := eval lazy head beta iota zeta delta -[fetch ext_decode execute dispatchInterrupt] in t.
Local Ltac at_user S := destruct S as [[? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ?].
(* K0.9's acts for User, where the instruction itself runs under the wider relation. *)
Lemma user_acts mem s a mpie w inst res index ws bs d k n :
  Poised s a false mpie -> InRam a -> Encodes w inst -> read_le32 mem a = w ->
  Serves mem s (dispatchInterrupt User) None [] [] d ->
  Serves mem s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) User) None [] [] k ->
  Does mem (updated [put_reg nextPC (Z_to_bv 64 (a + 4))] s) (execute inst) res ws bs n ->
  match res with ExecuteAs _ => False | _ => True end ->
  Does mem s (run_hart_active index) (Step_Execute (res, info false w inst))
    (put_reg nextPC (Z_to_bv 64 (a + 4)) :: ws) (bus_event a (Z_to_bv 32 w) :: bs) (30 + (d + k + n)).
Proof.
  intros S R E L I%serves_does G Ex As.
  pose proof (serves_does _ _ _ _ _ _ _ (fetch_serves mem s a false mpie w inst k S R E L G)) as Fe.
  destruct E as [_ _ D]. at_user S. cbn [destination] in *. eapply does_as;
    [ do 2 asks cur_privilege; runs_part I; asks cur_privilege; asks PC; do 2 asks cur_privilege;
      head_does to_active; runs_part Fe; asks PC; asks cur_privilege; asks PC; asks cur_privilege; head_does to_active;
      lazymatch goal with |- context [ext_decode ?v] =>
        replace (ext_decode v) with (Ret inst : M instruction) by (symmetry; exact D) end;
      asks elp; asks PC; eapply does_write; [exact (add_word a 4) |]; head_does to_active; runs_part Ex;
      destruct res; try contradiction; apply does_done; unfold info;
      rewrite ?extend_bits, ?reentrant; reflexivity
    | reflexivity | rewrite ?List.app_nil_r; reflexivity | rewrite ?List.app_nil_r; reflexivity | cbn; lia].
Qed.

(* Delivering a fault does not read which piece of the access failed. *)
Lemma offset_unused a o pc w :
  after_active (Step_Execute (Trap (User, access_fault a o, pc), w)) = after_active (Step_Execute (Trap (User,
    load_fault a, pc), w)).
Proof. reflexivity. Qed.
(* What one load does, in terms of the state it starts in. *)
Section Outcome.
  Variables (mem : ram) (b t p : Z) (n : Z) (u : bool) (s : regstate).
  Let w := read_le32 mem p.
  Let a := target s (source w) (offset w).
  Definition load_result : Step := Step_Execute (carried_out b a n (Z_to_bv 64 p), info false w (load_inst w n u)).
  Definition load_own : list update := put_reg nextPC (Z_to_bv 64 (p + 4)) ::
    (if whole b a n then put_gpr (dest w) (load_value u mem a n) else []).
  Definition load_last : list update :=
    (if whole b a n then [put_reg PC (Z_to_bv 64 (p + 4)); put_reg minstret (successor (register_lookup minstret s))]
     else fault_saves (blamed b a) (register_lookup mcause s) (Z_to_bv 64 p) ++
       [put_reg nextPC (Z_to_bv 64 t); put_reg PC (Z_to_bv 64 t)]) ++ [put_reg written_event_index None].
  Definition load_writes := samples s ++ load_own ++ load_last.
  Definition load_buses : list k05_event :=
    bus_event p (Z_to_bv 32 w) :: readings mem a (part n a) (Z.to_nat (pieces b a n)).
  Definition load_effects old : nat := (if Bool.eqb old (due s) then 12 else 14) + cost (source w)
    + 6 * Z.to_nat (pieces b a n) +
    if whole b a n then 55 + cost (dest w) else 163.
End Outcome.

Lemma fetch_open mem s b p : Allowed b -> b + 4096 <= p < b + 8192 -> p mod 4 = 0 -> Guarded 0x1d (slot0 b) s ->
  InRam p /\ Serves mem s (pmpCheck (Physaddr (Z_to_bv 64 p)) 4 (InstructionFetch tt) User) None [] [] 3.
Proof.
  intros A P D G. assert (InRam p) as R by (destruct A as (? & ? & ?); split; [lia | exact D]). split; [exact R |].
  apply performs_serves. pose proof (checks mem s b 0x1d (slot0 b) p (InstructionFetch tt) false A R
    ltac:(right; split; [right; reflexivity | reflexivity]) G ltac:(in_list)) as K.
  replace (in_window b 0x1d p) with true in K by (unfold in_window; cbn; lia). exact K.
Qed.
Theorem load_step mem b t p mpie old n u s index : let w := read_le32 mem p in
  Allowed b -> b + 4096 <= p < b + 8192 -> p mod 4 = 0 -> t mod 4 = 0 -> UserStart b t p mpie old s ->
    classify w = Loads n u ->
  LoadCalled mem index s (load_result mem b p n u s) (load_writes mem b t p n u s) (load_buses mem b p n s)
    (load_effects mem b p n s old).
Proof.
  intros w A P D T S C. pose proof (load_encodes mem p n u C) as En. fold w in En.
  pose proof (proj1 (load_facts _ _ _ C)) as I.
  destruct (load_ranges w) as (R1 & R2 & R3). destruct S as [S G V E Q].
  destruct (opens_at mem s p false mpie old index S Q) as (es & O & W & B & M).
  set (o := opened s) in *. set (r := updated [put_reg nextPC (Z_to_bv 64 (p + 4))] o).
  assert (Poised o p false mpie /\ Guarded 0x1d (slot0 b) o /\ register_lookup mie o = Z_to_bv 64 0) as (S1 & G1 & E1).
  { destruct S as [[? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ?], G. unfold o, samples. repeat split; through_writes. }
  assert (Confined r b mpie) as F.
  { destruct S1 as [[? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ?], G1. unfold r. constructor; [constructor | ..| split];
      through_writes. }
  destruct (fetch_open mem o b p A P D G1) as [Ra Fo].
  assert (forall k, 0 <= k < 32 -> held r k = held s k) as H.
  { intros k K. unfold r, o, samples. cbn [updated List.fold_left List.app projT1 projT2 put_reg].
    rewrite !held_apart; reflexivity || exact K. }
  assert (target r (source w) (offset w) = target s (source w) (offset w)) as Ta by (unfold target;
    rewrite H by exact R1; reflexivity).
  pose proof (load_runs mem r b mpie (Z_to_bv 64 p) (source w) (dest w) (offset w) u n A F I R1 R2 R3) as Ex.
  rewrite Ta in Ex.
  set (a := target s (source w) (offset w)) in *.
  assert (register_lookup PC r = Z_to_bv 64 p) as Pc by (destruct S1; unfold r; through_writes). specialize (Ex Pc).
  cbv zeta in Ex.
  pose proof (user_acts mem o p mpie w _ _ index _ _ 1 3 _ S1 Ra En eq_refl
    (performs_serves _ _ _ _ _ _ _ (nothing_enabled mem o false E1)) Fo Ex) as Ac.
  assert (Does mem (updated (load_own mem b p n u s) o) (after_active (load_result mem b p n u s)) false
    (load_last mem b t p n s) [] (if whole b a n then 10 else 38)) as L.
  { unfold load_own, load_last, load_result, carried_out. fold w. fold a.
    lazymatch goal with |- Does _ (updated (?x :: ?l) _) _ _ _ _ _ => change (updated (x :: l) o) with (updated l r)
      end.
    destruct (whole b a n).
    - pose proof (fun q N => gpr_apart q (dest w) (load_value u mem a n) r N R2) as Ap. apply performs_does.
      apply (retires mem _ User false (Z_to_bv 32 w) (load_inst w n u) (Z_to_bv 64 (p + 4))
        (register_lookup minstret s)).
      all: rewrite Ap by reflexivity; destruct S1 as [[? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ?]; unfold r;
             try through_writes.
      all: unfold o, samples; through_writes.
    - rewrite <- List.app_assoc, offset_unused.
      replace (register_lookup mcause s) with (register_lookup mcause r) by (unfold r, o, samples; through_writes).
      apply serves_does, (fault_delivered mem r (blamed b a) (Z_to_bv 64 p) t mpie _);
        [apply F | apply F | apply F | unfold r, o, samples; through_writes | exact T]. }
  replace (load_effects mem b p n s old) with (List.length es + (30 + (1 + 3 + (10 + cost (source w)
    + 6 * Z.to_nat (pieces b a n) +
    if whole b a n then 1 + cost (dest w) else 81)) + if whole b a n then 10 else 38))%nat
    by (unfold load_effects; fold w; fold a; rewrite M; destruct (Bool.eqb old (due s)), (whole b a n); lia).
  apply (call_finishes mem index s _ es _ _ _ _ _ O W B); [|exact L].
  apply Ac. unfold carried_out. destruct (whole b a n); exact Logic.I.
Qed.

Check load_step.

Print Assumptions field_range.
Print Assumptions field_word.
Print Assumptions load_encodes.
Print Assumptions load_ranges.
Print Assumptions call_finishes.
Print Assumptions user_acts.
Print Assumptions offset_unused.
Print Assumptions fetch_open.
Print Assumptions load_step.
