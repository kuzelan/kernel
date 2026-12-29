(* K1.4. What a NAPOT entry of the pinned model matches, for every value that a write can keep. No check yet. *)
From Stdlib Require Import NArith ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
Local Open Scope N_scope.

Definition napot_mode (c : mword 8) : Prop := pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A c) = NAPOT.
(* The register value for block q of the blocks with 2^(k+3) bytes: the bits of q, then a zero and k ones. *)
Definition block_value (q k : N) : N := q * 2 ^ (k + 1) + 2 ^ k - 1.
Lemma block_exists v : exists q k, v = block_value q k.
Proof.
  enough (G : forall p : positive, exists q k, N.pos p = q * 2 ^ (k + 1) + 2 ^ k).
  { destruct (G (N.succ_pos v)) as (q & k & E). exists q, k. unfold block_value. rewrite <- E, N.succ_pos_spec. lia. }
  induction p as [p _ | p (q & k & IH) |].
  - exists (N.pos p), 0. cbn. lia.
  - exists q, (k + 1). rewrite (N.pow_add_r 2 (k + 1) 1), (N.pow_add_r 2 k 1) in *. lia.
  - exists 0, 0. reflexivity.
Qed.

Local Open Scope Z_scope.
Lemma joined_bit q n r i : 0 <= n -> 0 <= r < 2 ^ n -> 0 <= i ->
  Z.testbit (q * 2 ^ n + r) i = if i <? n then Z.testbit r i else Z.testbit q (i - n).
Proof.
  intros N R I. destruct (Z.ltb_spec i n) as [L | L].
  - rewrite <- (Z.mod_pow2_bits_low _ n i L), Z.add_comm, Z.mod_add, Z.mod_small by lia. reflexivity.
  - replace i with ((i - n) + n) at 1 by lia.
    rewrite <- Z.div_pow2_bits, Z.div_add_l, Z.div_small, Z.add_0_r by lia. reflexivity.
Qed.
(* The model compares the value with its successor. They differ in the low ones and in the zero above them. *)
Lemma block_mask q k : 0 <= k -> let v := q * 2 ^ (k + 1) + (2 ^ k - 1) in
  Z.lxor v (v + 1) = Z.ones (k + 1) /\ Z.ldiff v (Z.ones (k + 1)) = q * 2 ^ (k + 1).
Proof.
  intros K v. assert (0 < 2 ^ k) as P by (apply Z.pow_pos_nonneg; lia).
  assert (2 ^ (k + 1) = 2 * 2 ^ k) as T by (rewrite Z.pow_add_r by lia; lia). unfold v. split.
  - apply Z.bits_inj'. intros i I. replace (q * 2 ^ (k + 1) + (2 ^ k - 1) + 1) with (q * 2 ^ (k + 1) + 2 ^ k) by lia.
    rewrite Z.lxor_spec, !joined_bit, Z.testbit_ones_nonneg by lia.
    destruct (Z.ltb_spec i (k + 1)); [| apply Bool.xorb_nilpotent].
    replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; lia).
    rewrite Z.testbit_ones_nonneg, Z.pow2_bits_eqb by lia.
    destruct (Z.ltb_spec i k), (Z.eqb_spec k i); reflexivity || lia.
  - rewrite Z.ldiff_ones_r, Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. f_equal.
    rewrite Z.div_add_l, Z.div_small by lia. lia.
Qed.
(* K0.12's window_any for every size. *)
Theorem napot_range c p width previous q k : napot_mode c -> (block_value q k < 2 ^ 64 - 1)%N ->
  pmpMatchAddr p width c (Z_to_bv 64 (Z.of_N (block_value q k))) previous =
  Interface.Ret (pmpRangeMatch (Z.of_N (q * 2 ^ (k + 3))) (Z.of_N ((q + 1) * 2 ^ (k + 3)))
    (uint (bits_of_physaddr p)) (uint width)).
Proof.
  intros C B. destruct p as [a]. set (v := Z.of_N (block_value q k)). assert (R : 0 <= v < 2 ^ 64 - 1) by lia.
  assert (V : v = Z.of_N q * 2 ^ (Z.of_N k + 1) + (2 ^ Z.of_N k - 1)).
  { unfold v, block_value. assert (0 < 2 ^ k)%N by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
    rewrite N2Z.inj_sub, N2Z.inj_add, N2Z.inj_mul, !N2Z.inj_pow, N2Z.inj_add by lia. lia. }
  destruct (block_mask (Z.of_N q) (Z.of_N k) ltac:(lia)) as [M F]. cbv zeta in M, F. rewrite <- V in M, F.
  assert (W : forall x, 0 <= x < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 x) = x)
    by (intros x X; rewrite Z_to_bv_unsigned; apply bv_wrap_small; exact X).
  assert (L : forall m, Z.land v (bv_wrap 64 (Z.lnot m)) = Z.ldiff v m).
  { intros m. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
    rewrite <- Z.land_ones, (Z.land_comm (Z.lnot m)), Z.land_assoc, Z.land_ones, Z.mod_small by lia.
    symmetry. apply Z.ldiff_land. }
  set (w := Z_to_bv 64 v). assert (E : bv_unsigned w = v) by (apply W; lia).
  assert (M' : bv_unsigned (bv_xor w (bv_add w (Z_to_bv 64 1))) = Z.ones (Z.of_N k + 1)).
  { rewrite bv_xor_unsigned, bv_add_unsigned, E, W by lia. change (2 ^ 64) with (bv_modulus 64) in R.
    rewrite bv_wrap_small by lia. exact M. }
  set (mask := bv_xor w (bv_add w (Z_to_bv 64 1))) in M'.
  assert (F' : bv_unsigned (bv_and w (bv_not mask)) = Z.of_N q * 2 ^ (Z.of_N k + 1))
    by (rewrite bv_and_unsigned, bv_not_unsigned, M', E, L; exact F).
  unfold pmpMatchAddr. rewrite C. change (xor_vec (n := 64) w (add_vec_int (a := 64) w 1)) with mask.
  change (and_vec (n := 64) w (not_vec (n := 64) mask)) with (bv_and w (bv_not mask)).
  assert (U : forall x : bv 64, uint (a := 64) x = bv_unsigned x) by (intros x; apply Z2N.id, bv_unsigned_in_range).
  cbv zeta. rewrite !U, M', F', Z.ones_equiv.
  assert (2 ^ (k + 3) = 4 * 2 ^ (k + 1))%N as T by (rewrite !N.pow_add_r; lia).
  assert (Z.of_N (2 ^ (k + 1)) = 2 ^ (Z.of_N k + 1)) as T' by (rewrite N2Z.inj_pow, N2Z.inj_add; reflexivity).
  rewrite T, !N2Z.inj_mul, N2Z.inj_add, T'. do 2 f_equal; lia.
Qed.
(* The model's range test in terms of bytes. *)
Theorem range_bytes e a width : (0 < extent_size e -> 0 < width ->
  let answer := pmpRangeMatch (Z.of_N (extent_start e)) (Z.of_N (extent_start e + extent_size e)) (Z.of_N a)
    (Z.of_N width) in
  (answer = PMP_Match <-> forall j, j < width -> in_extent e (a + j)) /\
  (answer = PMP_NoMatch <-> forall j, j < width -> ~ in_extent e (a + j)))%N.
Proof.
  destruct e as [s n]. unfold in_extent, pmpRangeMatch. cbn [extent_start extent_size]. intros S W.
  destruct (Z.leb_spec (Z.of_N a + Z.of_N width) (Z.of_N s)), (Z.leb_spec (Z.of_N (s + n)) (Z.of_N a)),
    (Z.leb_spec (Z.of_N s) (Z.of_N a)), (Z.leb_spec (Z.of_N a + Z.of_N width) (Z.of_N (s + n)));
    cbn [orb andb]; try lia; (split; (split; [intros A; try discriminate A; intros j J; lia |
      intros A; try reflexivity; exfalso])).
  all: first [pose proof (A 0%N); pose proof (A (width - 1)%N); lia | pose proof (A (N.max a s - a)%N); lia].
Qed.

Print Assumptions block_exists.
Print Assumptions joined_bit.
Print Assumptions block_mask.
Print Assumptions napot_range.
Print Assumptions range_bytes.
