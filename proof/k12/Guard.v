(* K0.12. The protection check and the memory map for a load of any size. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Fault.
From K12 Require Import Supply Split.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* K0.7's window lemma for an access of any size at any address. *)
Definition slot0 b := b / 4 + 1535.
Lemma window_any b a n prev : Allowed b -> Word a -> Word n ->
  pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 n) (Z_to_bv 8 0x1d) (Z_to_bv 64 (slot0 b)) prev =
  Ret (pmpRangeMatch (b + 4096) (b + 8192) a n).
Proof.
  intros (D & L & H) R N. set (k := b / 4096 + 1).
  assert (b = k * 4096 - 4096) as B by (unfold k; Z.to_euclidean_division_equations; lia).
  set (p := k * 2^10 + 511).
  replace (slot0 b) with p by (unfold slot0, p; rewrite B; change (2^10) with 1024;
    Z.to_euclidean_division_equations; lia).
  assert (Word p /\ Word (k * 2^10 + 512) /\ Word (k * 2^10)) as (V & V' & V0)
    by (unfold Word, p; change (2^10) with 1024; lia).
  assert (xor_vec (n := 64) (Z_to_bv 64 p) (add_vec_int (a := 64) (Z_to_bv 64 p) 1) = Z_to_bv 64 1023) as X.
  { change (add_vec_int (a := 64) (Z_to_bv 64 p) 1) with (add_vec (n := 64) (Z_to_bv 64 p) (Z_to_bv 64 1)).
    rewrite add_word. unfold p at 2. rewrite <- Z.add_assoc. change (511 + 1) with 512. apply bv_eq.
    change (bv_unsigned (bv_xor (Z_to_bv 64 p) (Z_to_bv 64 (k * 2^10 + 512))) = 1023).
    rewrite bv_xor_unsigned, !word_value by assumption.
    apply Z.bits_inj'. intros i I. unfold p. rewrite Z.lxor_spec, !split_bit by lia.
    change 1023 with (0 * 2^10 + 1023). rewrite split_bit by lia.
    destruct (Z.ltb_spec i 10); [|rewrite Z.bits_0; apply Bool.xorb_nilpotent].
    rewrite <- Z.lxor_spec. reflexivity. }
  assert (and_vec (n := 64) (Z_to_bv 64 p) (not_vec (n := 64) (Z_to_bv 64 1023)) = Z_to_bv 64 (k * 2^10)) as A.
  { apply bv_eq.
    change (bv_unsigned (bv_and (Z_to_bv 64 p) (bv_not (Z_to_bv 64 1023))) = bv_unsigned (Z_to_bv 64 (k * 2^10))).
    rewrite bv_and_unsigned, !word_value by assumption.
    change (bv_unsigned (bv_not (Z_to_bv 64 1023))) with (Z.ones 54 * 2^10 + 0).
    apply Z.bits_inj'. intros i I. pose proof (split_bit k 0 i ltac:(lia) I) as K. rewrite Z.add_0_r in K.
    unfold p. rewrite Z.land_spec, K, !split_bit by lia. destruct (Z.ltb_spec i 10).
    - rewrite Z.bits_0. apply Bool.andb_false_r.
    - rewrite <- Z.land_spec, Z.land_ones by lia. f_equal. apply Z.mod_small.
      unfold k. change (2^54) with 18014398509481984. Z.to_euclidean_division_equations; lia. }
  change (pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 n) (Z_to_bv 8 0x1d) (Z_to_bv 64 p) prev) with
    (let mask := xor_vec (n := 64) (Z_to_bv 64 p) (add_vec_int (a := 64) (Z_to_bv 64 p) 1) in
     let first := uint (a := 64) (and_vec (n := 64) (Z_to_bv 64 p) (not_vec (n := 64) mask)) in
     Ret (pmpRangeMatch (first * 4) ((first + uint (a := 64) mask + 1) * 4)
       (uint (a := 64) (Z_to_bv 64 a)) (uint (a := 64) (Z_to_bv 64 n))) : M pmpAddrMatch).
  cbv zeta. rewrite X, A, !uint_word by first [assumption | unfold Word; lia].
  f_equal. f_equal; rewrite B; change (2^10) with 1024; lia.
Qed.
Local Ltac slot_is r tac :=
  lazymatch goal with |- context [pmpMatchAddr ?a ?w ?c ?d ?e] =>
    replace (pmpMatchAddr a w c d e) with (Ret r : M pmpAddrMatch) by tac end; head_with to_test.
Local Ltac slot_off := consume pmpcfg_n; consume pmpaddr_n; do 2 consume pmpcfg_n; consume pmpaddr_n; head_with to_test;
  slot_is PMP_NoMatch ltac:(reflexivity).
Definition Closed b a n := a + n <= b + 4096 \/ b + 8192 <= a.
Definition Open b a n := b + 4096 <= a /\ a + n <= b + 8192.
Lemma guard_opens mem s b a n : Allowed b -> Word a -> In n sizes -> Guarded 0x1d (slot0 b) s -> Open b a n ->
  Performs mem s (pmpCheck (Physaddr (Z_to_bv 64 a)) n (Load Data) User) None [] [] 3.
Proof.
  intros A V I [C X] [O O']. assert (0 < n <= 8) as N by (cbn [sizes In] in I; lia).
  assert (forall prev, pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 n) (Z_to_bv 8 0x1d) (Z_to_bv 64 (slot0 b))
    prev = Ret PMP_Match) as W.
  { intro prev. rewrite window_any by (assumption || unfold Word; lia). f_equal. unfold pmpRangeMatch.
    rewrite (proj2 (Z.leb_gt (a + n) (b + 4096))), (proj2 (Z.leb_gt (b + 8192) a)), (proj2 (Z.leb_le (b + 4096) a)),
      (proj2 (Z.leb_le (a + n) (b + 8192))) by lia. reflexivity. }
  clear O O' A V N. cbn [sizes In] in I. destruct I as [<- | [<- | [<- | [<- | []]]]];
    do 2 consume pmpcfg_n; consume pmpaddr_n; head_with to_test; slot_is PMP_Match ltac:(symmetry; apply W);
    apply performs_done; reflexivity.
Qed.
Definition refusal := E_Load_Access_Fault tt.
Lemma guard_closes mem s b a n : Allowed b -> Word a -> In n sizes -> Guarded 0x1d (slot0 b) s -> Closed b a n ->
  Performs mem s (pmpCheck (Physaddr (Z_to_bv 64 a)) n (Load Data) User) (Some refusal) [] [] 78.
Proof.
  intros A V I [C X] O. assert (0 < n <= 8) as N by (cbn [sizes In] in I; lia).
  assert (forall prev, pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 n) (Z_to_bv 8 0x1d) (Z_to_bv 64 (slot0 b))
    prev = Ret PMP_NoMatch) as W.
  { intro prev. rewrite window_any by (assumption || unfold Word; lia). f_equal. unfold pmpRangeMatch, Closed in *.
    destruct (Z.leb_spec (a + n) (b + 4096)), (Z.leb_spec (b + 8192) a); cbn [orb]; reflexivity || lia. }
  clear O A V N. cbn [sizes In] in I. destruct I as [<- | [<- | [<- | [<- | []]]]];
    do 2 consume pmpcfg_n; consume pmpaddr_n; head_with to_test; slot_is PMP_NoMatch ltac:(symmetry; apply W);
    do 15 slot_off; apply performs_done; reflexivity.
Qed.

(* The memory map, for an access of any size at any address. *)
Lemma subset_any a n o m : Word a -> 0 < n <= 8 -> 0 <= o <= 0x80000000 -> 0 <= m < 0x10000000 -> o <= a ->
  a + n <= o + m ->
  range_subset (n := 64) (Z_to_bv 64 a) (Z_to_bv 64 n) (Z_to_bv 64 o) (Z_to_bv 64 m) = true.
Proof.
  intros A N O M L H. unfold range_subset, zopz0zIzJ_u. unfold Word in A.
  rewrite !add_word, !sub_word, !uint_word by (unfold Word; lia).
  rewrite !(proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.
Local Ltac to_map t := eval lazy head beta iota zeta delta -[matching_pma_region is_aligned_paddr pmpCheck] in t.
Lemma region_known (a : physaddr) n p : matching_pma_region k03_regions a n = Some p -> In p k03_regions.
Proof.
  unfold matching_pma_region. generalize (zero_extend' 64 (bits_of_physaddr a)). generalize (to_bits 64 n).
  intros m x. generalize k03_regions. intro l. induction l as [|r l IH]; cbn [matching_pma_region_bits_range];
    [discriminate |].
  destruct (range_subset x m _ _); [intros [= ->]; left; reflexivity | intro H; right; exact (IH H)].
Qed.
(* A load outside the window finds a region or the check refuses it here. *)
Lemma mapped mem s b a n : Allowed b -> Word a -> In n sizes -> Guarded 0x1d (slot0 b) s ->
  register_lookup pma_regions s = k03_regions ->
  let check := check_pma_with_pmp_priority (Load Data) PBMT_PMA User (Physaddr (Z_to_bv 64 a)) n false in
  Does mem s check (Ok (can_load a n)) [] [] 1 \/ Closed b a n /\ Does mem s check (Err refusal) [] [] 79.
Proof.
  intros A V I G P check. subst check. assert (0 < n <= 8) as N by (cbn [sizes In] in I; lia).
  destruct (matching_pma_region k03_regions (Physaddr (Z_to_bv 64 a)) n) eqn:M.
  - left. asks pma_regions. head_does to_map. rewrite M. apply region_known in M.
    unfold can_load, splitting. cbn [sizes In] in I.
    destruct I as [<- | [<- | [<- | [<- | []]]]], M as [<- | [<- | []]]; head_does to_map;
      destruct (is_aligned_paddr (Physaddr (Z_to_bv 64 a)) _); apply does_done; reflexivity.
  - right. assert (Closed b a n) as C.
    { destruct (Z.leb_spec (a + n) (b + 4096)); [left; assumption |].
      destruct (Z.leb_spec (b + 8192) a); [right; assumption |]. exfalso. destruct A as (D & L & T).
      unfold matching_pma_region in M.
      match type of M with context [zero_extend' 64 ?x] =>
        change (zero_extend' 64 x) with (zero_extend' (n := 64) 64 (Z_to_bv 64 a)) in M end.
      rewrite extend_word in M.
      assert (to_bits 64 n = Z_to_bv 64 n) as B
        by (cbn [sizes In] in I; destruct I as [<- | [<- | [<- | [<- | []]]]]; reflexivity). rewrite B in M. clear B.
      cbn [matching_pma_region_bits_range k03_regions PMA_Region_base PMA_Region_size] in M.
      destruct (range_subset _ _ _ _) in M; [discriminate |].
      match type of M with (if ?test then _ else _) = _ => change test with
        (range_subset (n := 64) (Z_to_bv 64 a) (Z_to_bv 64 n) (Z_to_bv 64 0x80000000) (Z_to_bv 64 0x8000000)) in M end.
      rewrite subset_any in M by (assumption || lia). discriminate. }
    split; [exact C |].
    pose proof (performs_does _ _ _ _ _ _ _ (guard_closes mem s b a n A V I G C)) as K.
    eapply does_as; [asks pma_regions; head_does to_map; rewrite M; head_does to_map; runs_part K; head_does to_map;
      apply does_done; reflexivity | reflexivity ..].
Qed.

Print Assumptions window_any.
Print Assumptions guard_opens.
Print Assumptions guard_closes.
Print Assumptions subset_any.
Print Assumptions region_known.
Print Assumptions mapped.
