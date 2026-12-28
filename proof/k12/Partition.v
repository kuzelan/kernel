(* K0.12. The decoder agrees with the table on every word. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects.
From K06 Require Import Replies.
From K12 Require Import Alternatives Table Compare.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Lemma judged_all w : Covered w -> Judges w 0 (alternatives w).
Proof.
  intro C. rewrite <- (firstn_skipn 34 (alternatives w)). apply judges_app; [exact (judged_0 w C) |].
  change (List.length (firstn 34 (alternatives w)) + 0)%nat with 34%nat.
  Ltac next H n a := match goal with |- Judges ?w _ (skipn a ?l) => rewrite <- (firstn_skipn n (skipn a l));
    apply judges_app; [exact (H w) |];
    rewrite skipn_skipn; change (n + a)%nat with (a + n)%nat end.
  next judged_34 60%nat 34%nat. change (Judges w 94 (skipn 94 (alternatives w))).
  next judged_94 60%nat 94%nat. change (Judges w 154 (skipn 154 (alternatives w))).
  next judged_154 60%nat 154%nat. change (Judges w 214 (skipn 214 (alternatives w))).
  next judged_214 60%nat 214%nat. change (Judges w 274 (skipn 274 (alternatives w))).
  next judged_274 60%nat 274%nat. change (Judges w 334 (skipn 334 (alternatives w))).
  exact (judged_334 w).
Qed.
Definition Answered w i last (from upto : nat) : Prop :=
  (exists x, In x table /\ fits (uns w) (snd (fst x)) = true /\ agrees w i (snd x)) \/
  (uns w = 0x10200073 /\ i = SRET tt) \/ (i = last /\ forall j, (from <= j < upto)%nat -> none_fits w (plan j)).
Lemma chain_verdict w last l : forall k, Judges w k l -> exists i,
  (vsha (uns w) = false -> first_of l last = returnM i) /\
  (forall mem s, sew_legal s -> exists n, Performs mem s (first_of l last) i [] [] n) /\
    Answered w i last k (k + List.length l).
Proof.
  induction l as [|a rest IH]; intros k J.
  - exists last. split; [reflexivity |]. split; [intros; exists 0%nat; apply performs_done; reflexivity |].
    right. right. split; [reflexivity | intros j; cbn [List.length]; lia].
  - destruct J as [J R]. destruct (IH (S k) R) as (i & P & Q & V). clear IH R.
    assert (exists K, first_of (a :: rest) last = Defs.bind a K /\ (forall r, K (Some r) = returnM r) /\
      K None = first_of rest last)
      as (K & -> & S & N) by (destruct rest; eexists; repeat split).
    destruct J as [(o & -> & O) | (Ve & E & O)].
    + change (Defs.bind (returnM o) K) with (K o). destruct o as [r |].
      * rewrite S. exists r. split; [reflexivity |]. split; [intros; exists 0%nat; apply performs_done; reflexivity |].
        destruct O as [(x & Fi & A) | O]; [left | right; left; exact O].
        apply find_some in Fi as [In' Fi]. apply filter_In in In' as [In' _]. exists x. split; [exact In' |].
        split; [destruct x as [[? ?] ?]; exact Fi | exact A].
      * rewrite N. exists i. split; [exact P |]. split; [exact Q |].
        destruct V as [V | [V | [V W]]]; [left; exact V | right; left; exact V | right; right]. split; [exact V |].
        intros j [B1 B2]. cbn [List.length] in B2. apply le_lt_eq_dec in B1 as [B1 | <-]; [apply W; lia | exact O].
    + exists i. split; [rewrite Ve; discriminate |]. split.
      * intros mem s L. destruct (Q mem s L) as [n H]. exists (1 + n)%nat.
        apply (performs_bind mem s a K None [] [] 1 i [] [] n (O mem s L)). cbn [updated List.fold_left]. rewrite N.
        exact H.
      * destruct V as [V | [V | [V W]]]; [left; exact V | right; left; exact V | right; right]. split; [exact V |].
        intros j [B1 B2]. cbn [List.length] in B2. apply le_lt_eq_dec in B1 as [B1 | <-]; [apply W; lia |].
        rewrite E. reflexivity.
Qed.
Lemma planned : forallb (fun '(name, _, _) => existsb (fun j => existsb (String.eqb name) (plan j)) (seq 0 394))
  table = true.
Proof. vm_compute. reflexivity. Qed.
Lemma decodes_covered (w : mword 32) : Covered w -> exists i,
  (vsha (uns w) = false -> ext_decode w = returnM i) /\
  (forall mem s, sew_legal s -> exists n, Performs mem s (ext_decode w) i [] [] n) /\ agrees w i (classify (uns w)).
Proof.
  intro U. destruct (chain_verdict w (ILLEGAL w) (alternatives w) 0 (judged_all w U)) as (i & P & Q & V).
  exists i. change (ext_decode w) with (encdec_backwards w). rewrite encdec_chain. split; [exact P |]. split;
    [exact Q |].
  destruct V as [([[name row] k] & In' & F & A) | [[E ->] | [-> N]]].
  - unfold classify. rewrite (found_once table (uns w) name row k table_apart In' F). exact A.
  - rewrite E. right. split; [exact E | reflexivity].
  - unfold classify. destruct (find _ table) as [[[name row] k] |] eqn:F; [|left; reflexivity]. exfalso.
    apply find_some in F as [In' F]. pose proof planned as T. rewrite forallb_forall in T. specialize (T _ In').
    cbv beta iota in T.
    apply existsb_exists in T as (j & J & T). apply in_seq in J. specialize (N j). unfold none_fits in N.
    rewrite forallb_forall in N. specialize (N ltac:(change (0 + List.length (alternatives w))%nat with 394%nat;
      lia) (name, row, k)).
    cbv beta iota in N. rewrite F in N. enough (false = true) by discriminate. apply N. apply filter_In. split;
      assumption.
Qed.
(* Every word, once no load is missing from the table. *)
Theorem decodes : uncovered = [] -> forall w : mword 32, exists i,
  (vsha (uns w) = false -> ext_decode w = returnM i) /\
  (forall mem s, sew_legal s -> exists n, Performs mem s (ext_decode w) i [] [] n) /\ agrees w i (classify (uns w)).
Proof. intros U w. apply decodes_covered. left. exact U. Qed.
Definition says_load (k : sort) (row : list (Z * Z * Z)) : bool := match k with
  | Loads n _ => existsb (Z.eqb n) [1; 2; 4; 8] && existsb (fun '(hi, lo, v) => (hi =? 6) && (lo =? 0) && (v =? 3))
    row | _ => true end.
Lemma rows_say_load : forallb (fun '(_, row, k) => says_load k row) table = true.
Proof. vm_compute. reflexivity. Qed.
Lemma load_facts w n u : classify w = Loads n u -> In n [1; 2; 4; 8] /\ field w 6 0 = 3.
Proof.
  unfold classify. destruct (find _ table) as [[[name row] k] |] eqn:F; [intros -> | discriminate].
  apply find_some in F as [I F]. pose proof rows_say_load as R. rewrite forallb_forall in R. specialize (R _ I).
  cbv beta iota in R.
  apply Bool.andb_true_iff in R as [N R]. apply existsb_exists in N as (m & N & E). apply Z.eqb_eq in E. subst m.
  split; [exact N |].
  apply existsb_exists in R as ([[hi lo] v] & In' & R). rewrite !Bool.andb_true_iff, !Z.eqb_eq in R.
  destruct R as [[-> ->] ->].
  unfold fits in F. rewrite forallb_forall in F. specialize (F _ In'). apply Z.eqb_eq in F. exact F.
Qed.
Theorem decodes_load w n u : classify (uns w) = Loads n u -> ext_decode w = returnM (load_of w n u).
Proof.
  intro C. destruct (decodes_covered w (or_intror (ex_intro _ n (ex_intro _ u C)))) as (i & P & _ & A).
  rewrite C in A. cbn [agrees] in A. rewrite <- A. apply P.
  unfold vsha. rewrite (proj2 (load_facts _ _ _ C)). reflexivity.
Qed.
(* The one illegal word that the decoder names an instruction. Executing it
   answers what an illegal instruction answers, in both privileges. *)
Lemma sret_refused mem s : register_lookup cur_privilege s = User \/ register_lookup cur_privilege s = Machine ->
  Performs mem s (execute (SRET tt)) (Illegal_Instruction tt) [] [] 2.
Proof.
  intros [P | P]; do 2 (eapply performs_read; [exact P |]); apply performs_done; reflexivity.
Qed.

Check decodes.
Check decodes_load.
Check sret_refused.

Print Assumptions judged_all.
Print Assumptions chain_verdict.
Print Assumptions planned.
Print Assumptions decodes_covered.
Print Assumptions decodes.
Print Assumptions rows_say_load.
Print Assumptions load_facts.
Print Assumptions decodes_load.
Print Assumptions sret_refused.
