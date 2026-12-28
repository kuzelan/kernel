(* K0.12. The parts that the model splits a misaligned load into. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Fault.
From K12 Require Import Supply.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The size of the parts the model splits a load of n bytes at a into. *)
Definition part n a := Z.gcd n a.
(* Everything the proofs below need to know about the parts, case by case. *)
Lemma part_cases n a : In n sizes -> a mod part n a = 0 /\
  (part n a = n \/ In (n, part n a) [(2, 1); (4, 1); (4, 2); (8, 1); (8, 2); (8, 4)] /\
    a mod (2 * part n a) = part n a).
Proof.
  intro I. unfold part. assert (forall m, Z.gcd m a = Z.gcd m (a mod 8) \/ ~ In m sizes) as G.
  { intro m. destruct (in_dec Z.eq_dec m sizes) as [J|]; [left | right; assumption].
    assert (exists k, 8 = m * k) as [k K] by (cbn [sizes In] in J;
      destruct J as [<- | [<- | [<- | [<- | []]]]]; [exists 8 | exists 4 | exists 2 | exists 1]; reflexivity).
    rewrite (Z.div_mod a 8) at 1 by discriminate. rewrite K at 1. rewrite <- Z.mul_assoc, Z.add_comm, (Z.mul_comm m).
    apply Z.gcd_add_mult_diag_r. }
  destruct (G n) as [-> | N]; [|contradiction]. clear G.
  assert (0 <= a mod 8 < 8) as R by (apply Z.mod_pos_bound; reflexivity).
  assert (exists r, a mod 8 = r /\ In r [0; 1; 2; 3; 4; 5; 6; 7]) as (r & E & J)
    by (exists (a mod 8); split; [reflexivity |]; revert R; generalize (a mod 8); intros r R; cbn [In]; clear - R; lia).
  rewrite E. cbn [sizes In] in I, J.
  destruct I as [<- | [<- | [<- | [<- | []]]]], J as [<- | [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]]];
    (let g := lazymatch goal with |- context [Z.gcd ?n ?r] => constr:(Z.gcd n r) end in let v :=
      eval vm_compute in g in change g with v);
    (split; [Z.to_euclidean_division_equations; lia |]);
    first [left; reflexivity | right; split; [in_list | Z.to_euclidean_division_equations; lia]].
Qed.


(* Bit i of an address, as the generated count of trailing zeros tests it. *)
Lemma bit_word a i : Word a -> 0 <= i < 64 ->
  eq_vec (access_vec_dec (a := 64) (Z_to_bv 64 a) i) (mword_of_int 1) = Z.testbit a i.
Proof.
  intros V I. transitivity (bool_decide (bv_extract (Z.to_N i) 1 (Z_to_bv 64 a) = Z_to_bv 1 1)); [reflexivity |].
  assert (bv_unsigned (bv_extract (Z.to_N i) 1 (Z_to_bv 64 a)) = Z.b2z (Z.testbit a i)) as E.
  { rewrite bv_extract_unsigned, word_value by exact V. unfold bv_wrap. change (bv_modulus 1) with 2.
    rewrite Z2N.id, Z.shiftr_div_pow2, Z.testbit_spec' by lia. reflexivity. }
  destruct (Z.testbit a i); [apply bool_decide_eq_true | apply bool_decide_eq_false]; rewrite bv_eq, E;
    [reflexivity | discriminate].
Qed.
Lemma zeros_of a k : Word a -> a mod 2^(k + 1) = 2^k -> k = 0 \/ k = 1 \/ k = 2 ->
  count_trailing_zeros (N := 64) (Z_to_bv 64 a) = k.
Proof.
  intros V E K.
  assert (forall i, 0 <= i <= k -> Z.testbit a i = (i =? k)) as B.
  { intros i I. rewrite <- (Z.mod_pow2_bits_low a (k + 1) i) by lia. rewrite E, Z.pow2_bits_eqb, Z.eqb_sym by lia.
    reflexivity. }
  assert (forall i, 0 <= i <= k -> eq_vec (access_vec_dec (a := 64) (Z_to_bv 64 a) i) (mword_of_int 1) = (i =? k)) as C
    by (intros i I; rewrite bit_word by (exact V || lia); exact (B i I)).
    destruct K as [-> | [-> | ->]].
  all: lazy -[eq_vec access_vec_dec Z_to_bv mword_of_int]; rewrite !C by lia; reflexivity.
Qed.
Lemma aligned_test a n : Word a -> 0 < n -> Z.eqb (Z.rem (uint (a := 64) (Z_to_bv 64 a)) n) 0 = (a mod n =? 0).
Proof. intros V N. rewrite uint_word, Z.rem_mod_nonneg by (exact V || unfold Word in V; lia). reflexivity. Qed.
(* The generated choice of the parts. *)
Definition splitting a n := if is_aligned_paddr (Physaddr (Z_to_bv 64 a)) n then CannotSplit else CanSplit.
Definition can_load a n := {| Phys_Mem_Access_Info_splittable := splitting a n;
  Phys_Mem_Access_Info_granule_size_exp := 0 |}.
Lemma splits a n : Word a -> In n sizes ->
  split_misaligned (Physaddr (Z_to_bv 64 a)) n (Phys_Mem_Access_Info_granule_size_exp (can_load a n))
    (Phys_Mem_Access_Info_splittable (can_load a n)) = Ret (n / part n a, part n a).
Proof.
  cbn [can_load Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
  intros V I. destruct (part_cases n a I) as [D C]. assert (0 < n) as N by (cbn [sizes In] in I; lia).
  unfold splitting, split_misaligned, is_aligned_paddr. rewrite aligned_test by assumption. destruct C as [E | [C M]].
  - rewrite E in D |- *. rewrite D, Z.div_same by lia. reflexivity.
  - generalize dependent (part n a). intros g D C M. assert (a mod n <> 0) as O.
    { cbn [In] in C. repeat destruct C as [[= <- <-] | C]; [.. | contradiction]; Z.to_euclidean_division_equations;
        lia. }
    rewrite (proj2 (Z.eqb_neq _ _) O). assert (exists k, g = 2^k /\ (k = 0 \/ k = 1 \/ k = 2)) as (k & -> & K)
      by (cbn [In] in C; repeat destruct C as [[= _ <-]
        | C]; [exists 0 | exists 0 | exists 1 | exists 0 | exists 1 | exists 2 | contradiction]; (split;
          [reflexivity | in_list])).
    assert (count_trailing_zeros (N := 64) (Z_to_bv 64 a) = k) as Z by
      (apply zeros_of; [exact V | rewrite Z.add_comm, Z.pow_add_r by lia; exact M | exact K]).
    cbn [In] in C; repeat destruct C as [[= <- G] | C]; [.. | contradiction];
      destruct K as [-> | [-> | ->]]; try discriminate G; cbn [generic_eq].
    all: unfold split_access; rewrite Z; reflexivity.
Qed.

(* An access across a page only matters with virtual memory, which is off. *)
Lemma page_split a n : Word a -> In n sizes -> exists x y, split_on_page_boundary (n :=
  64) (Z_to_bv 64 a) n = Ret (x, y).
Proof.
  intros V I. assert (0 < n <= 8) as N by (cbn [sizes In] in I; lia).
  unfold split_on_page_boundary. cbv zeta.
  lazymatch goal with |- exists x y, (if ?t then _ else _) = _ => destruct t eqn:T end; [do 2 eexists; reflexivity |].
  assert (4096 < a mod 4096 + n) as C.
  { apply Z.nle_gt. intro L. rewrite <- Bool.not_true_iff_false in T. apply T. clear T.
    unfold eq_vec. apply bool_decide_eq_true.
    set (mask := Z_to_bv 64 (Z.ones 52 * 2^12)).
    transitivity (and_vec (n := 64) (Z_to_bv 64 a) mask); [reflexivity |].
    transitivity (and_vec (n := 64) (Z_to_bv 64 (a + (n - 1))) mask).
    - apply bv_eq. change (bv_unsigned (bv_and (Z_to_bv 64 a) mask) = bv_unsigned (bv_and (Z_to_bv 64 (a + (n - 1)))
        mask)).
      assert (Word (a + (n - 1))) as V' by (unfold Word in *; Z.to_euclidean_division_equations; lia).
      rewrite !bv_and_unsigned, !word_value by assumption.
      change (bv_unsigned mask) with (Z.ones 52 * 2^12). apply Z.bits_inj'. intros i J. rewrite !Z.land_spec.
      destruct (Z.ltb_spec i 12); [rewrite Z.mul_pow2_bits_low by lia; rewrite !Bool.andb_false_r; reflexivity |].
      f_equal. replace i with (i - 12 + 12) by lia. rewrite <- !Z.div_pow2_bits by lia. f_equal.
      change (2^12) with 4096. Z.to_euclidean_division_equations; lia.
    - f_equal. replace (a + (n - 1)) with (a + n - 1) by lia. rewrite <- sub_word, <- add_word. reflexivity. }
  assert (uint (subrange_vec_dec (n := 64) (Z_to_bv 64 a) (3 - 1) 0) = a mod 8) as U.
  { change (Z.of_N (Z.to_N (bv_unsigned (bv_extract 0 3 (Z_to_bv 64 a)))) = a mod 8).
    rewrite Z2N.id by apply bv_unsigned_in_range. rewrite bv_extract_unsigned, word_value by exact V.
    change (Z.of_N 0) with 0. rewrite Z.shiftr_0_r. reflexivity. }
  rewrite U. change (pow2 3) with 8.
  assert ((8 - a mod 8 <? n) = true) as W by (apply Z.ltb_lt; Z.to_euclidean_division_equations; lia).
  exists (8 - a mod 8), (n - (8 - a mod 8)). revert W. generalize (8 - a mod 8 <? n). intros b ->. reflexivity.
Qed.

Print Assumptions part_cases.
Print Assumptions bit_word.
Print Assumptions zeros_of.
Print Assumptions aligned_test.
Print Assumptions splits.
Print Assumptions page_split.
