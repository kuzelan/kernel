(* K1.6 and K1.7. The regions of one entry and their register values, as facts about numbers. The proofs of the encoder
   and of the decoder use them. The definitions of these two do not. *)
From Stdlib Require Import NArith ZArith Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
From K1 Require Import Address Region Napot Representable.
Local Open Scope N_scope.

(* Block q of the blocks with 2^(k+3) bytes. If it is a region, block_value q k is its register value. *)
Definition napot_block (q k : N) : Extent := extent (q * 2 ^ (k + 3)) (2 ^ (k + 3)).
Lemma block_bound q k : is_region (napot_block q k) = true -> block_value q k < 2 ^ 54.
Proof.
  unfold is_region, extent_end, napot_block, block_value. rewrite andb_true_iff, N.ltb_lt, N.leb_le, address_width.
  cbn [extent_start extent_size]. change (2 ^ 56) with (4 * 2 ^ 54).
  assert (0 < 2 ^ k) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate). rewrite !N.pow_add_r. nia.
Qed.
(* A number below 2^64 as a word, and a word as a number. *)
Lemma word_number (v : mword 64) n : n < 2 ^ 64 -> v = Z_to_bv 64 (Z.of_N n) <-> Z.to_N (bv_unsigned v) = n.
Proof.
  intros B. pose proof (bv_unsigned_in_range _ v) as V. split; [intros -> | intros <-].
  - rewrite Z_to_bv_small, N2Z.id; [reflexivity | change (bv_modulus _) with (2 ^ 64)%Z; lia].
  - rewrite Z2N.id by lia. symmetry. apply Z_to_bv_bv_unsigned.
Qed.
(* A register value describes a region exactly if this region is a block and the value is the number of this block. This
   holds for all values of 64 bits. napot_range leaves out the last one, which has no zero above its ones. *)
Theorem described_block v e : is_region e = true ->
  (Describes v e <-> exists q k, Z.to_N (bv_unsigned v) = block_value q k /\ e = napot_block q k).
Proof.
  intros R. pose proof (bv_unsigned_in_range _ v) as V. change (bv_modulus _) with (2 ^ 64)%Z in V. split.
  - intros D. destruct (block_exists (Z.to_N (bv_unsigned v))) as (q & k & W). exists q, k. split; [exact W |].
    assert (E : extent_start e + extent_size e <= 0x100000000000000 /\ 0 < extent_size e)
      by (revert R; unfold is_region, extent_end; rewrite andb_true_iff, N.ltb_lt, N.leb_le; tauto).
    destruct (N.eq_dec (block_value q k) (2 ^ 64 - 1)) as [T | T].
    { exfalso. rewrite T in W. apply word_number in W; [subst v | reflexivity].
      pose proof (proj2 (describes_byte _ e 0x100000000000000 D eq_refl) eq_refl) as I. unfold in_extent in I. lia. }
    assert (D' : Describes v (napot_block q k))
      by (rewrite (proj2 (word_number v (block_value q k) ltac:(lia)) W); apply block_describes; lia).
    assert (P : 0 < 2 ^ (k + 3)) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
    (* The two have the same bytes, so they have the same first and last one. *)
    assert (I : forall a, a < 0x10000000000000000 -> in_extent e a <-> in_extent (napot_block q k) a)
      by (intros a A; rewrite (describes_byte v _ a D A), (describes_byte v _ a D' A); reflexivity).
    unfold napot_block, in_extent in *. destruct e as [s n]. cbn [extent_start extent_size] in *.
    set (m := 2 ^ (k + 3)) in *.
    pose proof (I s). pose proof (I (q * m)). pose proof (I (s + n - 1)). pose proof (I (s + n)). f_equal; lia.
  - intros (q & k & W & ->). apply block_bound in R. apply word_number in W; [| lia]. subst v.
    apply block_describes. lia.
Qed.
Lemma region_block e : representable_region e = true -> exists q k, e = napot_block q k.
Proof.
  intros [R (v & _ & D)]%representable_exact. apply described_block in D as (q & k & _ & E); [eauto | exact R].
Qed.

Print Assumptions block_bound.
Print Assumptions word_number.
Print Assumptions described_block.
Print Assumptions region_block.
