(* K1.10. The check stops at the first difference. Only the pairs it reaches need to be fetchable. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K12 Require Import Registers.
From K1 Require Import Representable Rights Slots Masked Unlocked Packed Code Routine Stuck PmpCalls SwitchCode.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition switch_args s c v := Packs (held s 5) c /\ forall i, 0 <= i < 8 -> held s (10 + i) = v i.
Definition switch_matches t c v :=
  (forall i, 0 <= i < 8 -> slot_byte t i = c i /\ slot_value t i = v i) /\
  (forall i, 8 <= i < 16 -> slot_byte t i = Z_to_bv 8 0).
Definition switch_tests s :=
  eq_vec (packed_bytes s 0) (held s 5) :: eq_vec (packed_bytes s 1) (held s 0) ::
  map (fun i => eq_vec (slot_value s i) (held s (10 + i))) [0; 1; 2; 3; 4; 5; 6; 7].
Fixpoint pairs_read (xs : list bool) : nat :=
  match xs with [] => O | true :: ys => S (pairs_read ys) | false :: _ => 1%nat end.

Lemma switch_zero_packs : Packs (Z_to_bv 64 0) (fun _ => Z_to_bv 8 0).
Proof. intros j t _ _. change (Z.testbit 0 (8 * j + t) = Z.testbit 0 t). rewrite !Z.bits_0. reflexivity. Qed.
Lemma switch_packed s g w f : 0 <= g < 2 -> Packs w f ->
  (eq_vec (packed_bytes s g) w = true <-> forall j, 0 <= j < 8 -> slot_byte s (8 * g + j) = f j).
Proof.
  intros G P. pose proof (proj1 (bytes_read (fun _ => Z_to_bv 8 0) s g G)) as B.
  rewrite eq_vec_true_iff. split.
  - intros E j J. rewrite <- (lane_of _ _ j B J), <- (lane_of _ _ j P J), E. reflexivity.
  - intros E. apply (packs_same _ _ f); [eapply packs_ext; [exact E | exact B] | exact P].
Qed.
Theorem switch_test_exact s c v : switch_args s c v ->
  (forallb id (switch_tests s) = true <-> switch_matches s c v).
Proof.
  intros [P V]. set (is := [0; 1; 2; 3; 4; 5; 6; 7]).
  assert (forall i, In i is <-> 0 <= i < 8) as I by (intros i; unfold is; cbn [In]; lia).
  unfold switch_tests. fold is. cbn [forallb id].
  rewrite !Bool.andb_true_iff, (switch_packed s 0 _ _ ltac:(lia) P),
    (switch_packed s 1 _ _ ltac:(lia) switch_zero_packs), forallb_forall.
  split.
  - intros (B & U & A). split.
    + intros i J. split; [exact (B i J) |]. rewrite <- V by exact J. apply eq_vec_true_iff.
      apply A, in_map_iff. exists i. split; [reflexivity |]. exact (proj2 (I i) J).
    + intros i J. replace i with (8 * 1 + (i - 8)) by lia. apply U. lia.
  - intros [L H]. split; [intros i J; exact (proj1 (L i J)) |]. split; [intros j J; apply H; lia |].
    intros x X. apply in_map_iff in X as (i & <- & J). apply I in J. unfold id.
    rewrite V by exact J. apply eq_vec_true_iff. exact (proj2 (L i J)).
Qed.
Theorem switch_locked s c i : Packs (held s 5) c -> (forall j, 0 <= j < 8 -> legal_config (c j) = true) ->
  0 <= i < 16 -> pmpLocked (slot_byte s i) = true -> forallb id (switch_tests s) = false.
Proof.
  intros P L I K. destruct (forallb id (switch_tests s)) eqn:E; [| reflexivity].
  apply (switch_test_exact s c (fun j => held s (10 + j)) (conj P (fun _ _ => eq_refl))) in E as [A B].
  destruct (Z.lt_ge_cases i 8).
  - rewrite (proj1 (A i ltac:(lia))), (proj2 (byte_settled _ (L i ltac:(lia)))) in K. discriminate.
  - rewrite B in K by lia. discriminate.
Qed.

Lemma switch_place b k : switch_base b -> (k < 33)%nat ->
  InRam (b + 4 * Z.of_nat k) /\ Encodes (switch_word k) (switch_instruction k).
Proof. intros B K. exact (pmp_in_place b 33 switch_word switch_instruction k B switch_encodes K). Qed.

(* Either way the branch changes only bookkeeping registers. *)
Lemma switch_bne mem s a w d r clock index :
  0 <= r < 32 -> -4096 <= d < 4096 -> InRam a -> InRam (a + d) ->
  Encodes w (BTYPE (Z_to_bv 13 d, xreg r, xreg 7, BNE)) -> Masked s a ->
  read_le32 mem a = w -> may_fetch s a -> (forall j, clocked (clock j)) ->
  exists t, Follows mem clock index s [(a, w, [])]
    (if eq_vec (n := 64) (held s 7) (held s r) then a + 4 else a + d) t /\ frame s t bookkept.
Proof.
  intros R D A B E M W G C. set (same := eq_vec (n := 64) (held s 7) (held s r)).
  set (own := if same then [] else [put_reg nextPC (Z_to_bv 64 (a + d))]).
  destruct (pmp_follow_word mem clock index s a w _ own (if same then a + 4 else a + d) A E M W G C)
    as (t & F & K).
  - unfold own. destruct same; cbn; tauto.
  - intros u H Pc. destruct (pmp_compare mem u a d 7 r ltac:(lia) R D B Pc) as [n X].
    rewrite (pmp_held s u 7 [] ltac:(lia) H ltac:(tauto)), (pmp_held s u r [] R H ltac:(tauto)) in X.
    exists n. exact X.
  - unfold own. destruct same; cbn [updated List.fold_left projT1 projT2 put_reg]; apply register_lookup_set.
  - exists t. replace (filter of_pmp own) with ([] : list update) in F by (unfold own; destruct same; reflexivity).
    split; [exact F |]. intros q J. rewrite K by exact J. apply updated_elsewhere.
    unfold own. destruct same; [intros [] |]. intros [<- | []]. apply J. cbn. tauto.
Qed.

Theorem switch_branch mem s b o rs clock index :
  In (o, rs) [(48,5); (56,0); (64,10); (72,11); (80,12); (88,13); (96,14); (104,15); (112,16); (120,17)] ->
  held s 7 <> held s rs -> Masked s (b + o) -> InRam (b + o) -> InRam (b + 128) ->
  let w := switch_word (Z.to_nat (o / 4)) in
  read_le32 mem (b + o) = w -> read_le32 mem (b + 128) = 0x6f ->
  may_fetch s (b + o) -> may_fetch s (b + 128) -> (forall j, clocked (clock j)) ->
  exists t, Follows mem clock index s [(b + o, w, [])] (b + 128) t /\ Stuck mem t (b + 128) /\ frame s t bookkept.
Proof.
  intros I D M A B w W L G H C.
  assert (0 <= rs < 32 /\ 48 <= o <= 120 /\ (Z.to_nat (o / 4) < 33)%nat /\
    switch_instruction (Z.to_nat (o / 4)) = BTYPE (Z_to_bv 13 (128 - o), xreg rs, xreg 7, BNE)) as (R & O & K0 & X).
  { cbn [In] in I. repeat destruct I as [I | I]; [.. | contradiction].
    all: injection I as <- <-; repeat split; try lia; reflexivity. }
  pose proof (switch_encodes _ K0) as E. rewrite X in E.
  assert (b + o + (128 - o) = b + 128) as T by lia.
  destruct (switch_bne mem s (b + o) w (128 - o) rs clock index R ltac:(lia) A
    ltac:(rewrite T; exact B) E M W G C) as (t & F & K).
  destruct (eq_vec (n := 64) (held s 7) (held s rs)) eqn:Q; [apply eq_vec_true_iff in Q; contradiction |].
  rewrite T in F. exists t. split; [exact F |]. split; [| exact K]. constructor.
  - exact (follows_last _ _ _ _ _ _ _ F).
  - exact B.
  - exact L.
  - apply (fetch_same s); [apply K; cbn; intuition discriminate .. | exact H].
Qed.

(* Number the pairs from zero. Each reads into t2, which is never the other operand. *)
Definition switch_seen s j : mword 64 :=
  match j with O => packed_bytes s 0 | S O => packed_bytes s 1 | S (S i) => slot_value s (Z.of_nat i) end.
Definition switch_rs j := match j with O => 5 | S O => 0 | S (S i) => 10 + Z.of_nat i end.
Definition switch_equal s j := eq_vec (switch_seen s j) (held s (switch_rs j)).
Definition switch_get j :=
  match j with O => get_bytes 0 | S O => get_bytes 8 | S (S i) => get_address (Z.of_nat i) end.
Definition switch_keep := bookkept ++ [R_bitvector_64 x7].
Definition switch_fetches b k n :=
  map (fun i => (b + 4 * Z.of_nat i, switch_word i, ([] : list update))) (seq k n).

Lemma switch_read mem s u j : (j < 10)%nat -> register_lookup cur_privilege u = Machine ->
  register_lookup pmpcfg_n u = register_lookup pmpcfg_n s ->
  register_lookup pmpaddr_n u = register_lookup pmpaddr_n s ->
  exists n, Serves mem u (execute (switch_get j)) (Retire_Success tt) [put_reg x7 (switch_seen s j)] [] n.
Proof.
  intros J M C A.
  assert (forall g, 0 <= g < 2 -> packed_bytes s g = packed_bytes u g) as Same.
  { intros g G. apply (packs_same _ _ _ (proj1 (bytes_read mem s g G))).
    eapply packs_ext; [| exact (proj1 (bytes_read mem u g G))]. intros i _. unfold slot_byte. rewrite C. reflexivity. }
  destruct j as [|[|i]]; cbn [switch_seen switch_get].
  - rewrite Same by lia. exact (does_get_bytes mem u 0 ltac:(lia) M).
  - rewrite Same by lia. exact (does_get_bytes mem u 8 ltac:(lia) M).
  - unfold slot_value. rewrite <- A. exact (does_get_address mem u (Z.of_nat i) ltac:(lia) M).
Qed.

Lemma switch_pair mem clock index s0 s b j k : switch_base b -> (j < 10)%nat -> (k = 11 + 2 * j)%nat ->
  Masked s (b + 4 * Z.of_nat k) -> frame s0 s switch_keep ->
  (forall i, (k <= i <= S k)%nat ->
    read_le32 mem (b + 4 * Z.of_nat i) = switch_word i /\ may_fetch s0 (b + 4 * Z.of_nat i)) ->
  (forall i, clocked (clock i)) ->
  exists t, pmp_run mem clock index s (switch_fetches b k 2)
    (if switch_equal s0 j then b + 4 * Z.of_nat (S (S k)) else b + 128) t switch_keep.
Proof.
  intros B J K M F G C. set (r := switch_rs j). set (d := 128 - 4 * Z.of_nat (S k)).
  assert (0 <= r < 32 /\ ~ In (gpr r) [R_bitvector_64 x7] /\
    switch_instruction k = switch_get j /\
    switch_instruction (S k) = BTYPE (Z_to_bv 13 d, xreg r, xreg 7, BNE)) as (R & D & X & Y).
  { unfold d, r. subst k. do 10 (destruct j as [|j]; [repeat split; try lia; cbn; intuition discriminate |]). lia. }
  destruct (switch_place b k B ltac:(lia)) as [A E]. rewrite X in E.
  destruct (switch_place b (S k) B ltac:(lia)) as [A' E']. rewrite Y in E'.
  destruct (G k ltac:(lia)) as [W H]. destruct (G (S k) ltac:(lia)) as [W' H'].
  destruct (pmp_follow_word mem clock index s _ _ _ [put_reg x7 (switch_seen s0 j)] (b + 4 * Z.of_nat (S k))
    A E M W) as (u & L & U).
  - apply (fetch_same s0); [apply F; cbn; intuition discriminate .. | exact H].
  - exact C.
  - cbn. tauto.
  - intros v V _. apply switch_read; [exact J | | |].
    + rewrite V by (cbn; intuition discriminate). apply M.
    + rewrite V, F by (cbn; intuition discriminate). reflexivity.
    + rewrite V, F by (cbn; intuition discriminate). reflexivity.
  - cbn [updated List.fold_left projT1 projT2 put_reg]. rewrite irrelevant_register_set by reflexivity.
    rewrite register_lookup_set. f_equal. lia.
  - assert (frame s u switch_keep) as Fu.
    { intros q N. rewrite U by (intros I; apply N, in_or_app; left; exact I).
      apply updated_elsewhere. intros I. apply N, in_or_app. right. exact I. }
    assert (frame s0 u switch_keep) as F0 by (intros q N; rewrite Fu by exact N; exact (F q N)).
    assert (b + 4 * Z.of_nat (S k) + d = b + 128) as T by (unfold d; lia).
    assert (InRam (b + 128)) as End by exact (proj1 (switch_place b 32 B ltac:(lia))).
    destruct (switch_bne mem u _ _ d r clock (index + 1) R ltac:(unfold d; lia) A'
      ltac:(rewrite T; exact End) E' (follows_last _ _ _ _ _ _ _ L) W') as (v & L' & V).
    + apply (fetch_same s0); [apply F0; cbn; intuition discriminate .. | exact H'].
    + exact C.
    + assert (held u 7 = switch_seen s0 j) as Read.
      { change (register_lookup x7 u = switch_seen s0 j).
        rewrite U by (cbn; intuition discriminate). apply register_lookup_set. }
      rewrite Read, (pmp_held s0 u r _ R F0 D), T in L'.
      replace (b + 4 * Z.of_nat (S k) + 4) with (b + 4 * Z.of_nat (S (S k))) in L' by lia.
      exists v. change (switch_fetches b k 2) with (switch_fetches b k 1 ++ switch_fetches b (S k) 1).
      eapply (pmp_join _ _ _ _ _ _ _ _ _ _ _ (pmp_one _ _ _ _ _ _ _ _ _ _ L Fu)).
      apply pmp_one; [exact L' |]. intros q N. apply V. intro I. apply N, in_or_app. left. exact I.
Qed.

(* Continue only after an equal pair. Fetch permissions are those at the first read. *)
Lemma switch_pairs mem clock s0 b : switch_base b -> (forall i, clocked (clock i)) ->
  forall n j k index s, (j + n = 10)%nat -> (k = 11 + 2 * j)%nat ->
  Masked s (b + 4 * Z.of_nat k) -> frame s0 s switch_keep ->
  let xs := map (switch_equal s0) (seq j n) in
  (forall i, (k <= i < k + 2 * pairs_read xs)%nat ->
    read_le32 mem (b + 4 * Z.of_nat i) = switch_word i /\ may_fetch s0 (b + 4 * Z.of_nat i)) ->
  exists t, pmp_run mem clock index s (switch_fetches b k (2 * pairs_read xs))
    (if forallb id xs then b + 124 else b + 128) t switch_keep.
Proof.
  intros B C n. induction n as [| n IH]; intros j k index s J K M F xs G.
  - exists s. split.
    + split; [| reflexivity]. replace (b + 4 * Z.of_nat k) with (b + 124) in M by lia. exact M.
    + split; [intros q _; reflexivity | intros [|i] a w ws E; discriminate].
  - set (ys := map (switch_equal s0) (seq (S j) n)).
    change xs with (switch_equal s0 j :: ys) in G |- *.
    assert (0 < pairs_read (switch_equal s0 j :: ys))%nat as P
      by (destruct (switch_equal s0 j); cbn [pairs_read]; lia).
    destruct (switch_pair mem clock index s0 s b j k B ltac:(lia) K M F
      ltac:(intros i I; apply G; lia) C) as [u U].
    destruct (switch_equal s0 j) eqn:E; [| exists u; exact U].
    cbn [pairs_read forallb id andb] in G |- *.
    replace (2 * S (pairs_read ys))%nat with (S (S (2 * pairs_read ys))) in G |- * by lia.
    assert (frame s0 u switch_keep) as H.
    { intros q N. rewrite (proj1 (proj2 U) q N). exact (F q N). }
    destruct (IH (S j) (S (S k)) (index + 2) u ltac:(lia) ltac:(lia)
      (follows_last _ _ _ _ _ _ _ (proj1 U)) H) as [t T].
    + fold ys. intros i I. apply G. lia.
    + exists t. exact (pmp_join _ _ _ _ _ _ _ _ _ _ _ U T).
Qed.

Theorem switch_check mem s b clock index :
  switch_base b -> Masked s (b + 44) ->
  (forall k, (11 <= k < 11 + 2 * pairs_read (switch_tests s))%nat ->
    read_le32 mem (b + 4 * Z.of_nat k) = switch_word k /\ may_fetch s (b + 4 * Z.of_nat k)) ->
  (forall j, clocked (clock j)) ->
  let xs := switch_tests s in
  let calls := map (fun k => (b + 4 * Z.of_nat k, switch_word k, ([] : list update))) (seq 11 (2 * pairs_read xs)) in
  exists t, Follows mem clock index s calls (if forallb id xs then b + 124 else b + 128) t /\
    frame s t (bookkept ++ [R_bitvector_64 x7]).
Proof.
  intros B M G C xs calls.
  destruct (switch_pairs mem clock s b B C 10%nat 0%nat 11%nat index s eq_refl eq_refl M
    ltac:(intros q _; reflexivity) G) as (t & F & K & _). exists t. exact (conj F K).
Qed.

Print Assumptions switch_zero_packs.
Print Assumptions switch_packed.
Print Assumptions switch_test_exact.
Print Assumptions switch_locked.
Print Assumptions switch_place.
Print Assumptions switch_bne.
Print Assumptions switch_branch.
Print Assumptions switch_read.
Print Assumptions switch_pair.
Print Assumptions switch_pairs.
Print Assumptions switch_check.
