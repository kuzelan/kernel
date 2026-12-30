(* K1.6. The value of the address register for one region. The configuration byte is config_for of K1.5. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
From K1 Require Import Address Region Napot Representable Rights Blocks.
Import ListNotations.
Local Open Scope N_scope.

(* 64-bit words in and out: the word number of the start, with low ones for half the size. RV64I has an instruction for
   each of the four operations. *)
Definition address_bits (start size : mword 64) : mword 64 :=
  or_vec (shiftr start 2) (add_vec_int (shiftr size 3) (-1)).
(* A region that K1.4 refuses gets no value. *)
Definition encode_region (e : Extent) : option (mword 64) :=
  if representable_region e then
    Some (address_bits (Z_to_bv 64 (Z.of_N (extent_start e))) (Z_to_bv 64 (Z.of_N (extent_size e))))
  else None.

(* Does an entry with v match the byte before e, its first, its last and the byte after it? No byte is before 0. *)
Definition edges (v : mword 64) (e : Extent) : list bool :=
  map (fun a => match pmpMatchAddr (Physaddr (Z_to_bv 64 (Z.of_N a))) (Z_to_bv 64 1) (Z_to_bv 8 0x18) v (Z_to_bv 64 0)
                with Interface.Ret PMP_Match => true | _ => false end)
    (if extent_start e =? 0 then [0; extent_end e - 1; extent_end e]
     else [extent_start e - 1; extent_start e; extent_end e - 1; extent_end e]).
(* The seven cases of the specification: the smallest region, two pages and the largest region. Then 4 KiB one grain
   off, 4 bytes, and 4 KiB with a bit that a write would drop. The four controls of K1.6 have to fail here. *)
Theorem encoder_answers :
  map (fun e => option_map (fun v => (Z.to_N (bv_unsigned v), edges v e)) (encode_region e))
    [extent ram_base 8; extent ram_base 4096; extent (address_space - 4096) 4096; extent 0 address_space;
     extent (ram_base + 4100) 4096; extent ram_base 4; extent (address_space + ram_base) 4096] =
  [Some (0x20000000, [false; true; true; false]); Some (0x200001ff, [false; true; true; false]);
   Some (2 ^ 54 - 513, [false; true; true; false]); Some (2 ^ 53 - 1, [true; true; false]); None; None; None].
Proof. vm_compute. reflexivity. Qed.

(* No bit of the address is lost: the word is the number that K1.4 has for this block. *)
Lemma address_number q k : block_value q k < 2 ^ 54 ->
  address_bits (Z_to_bv 64 (Z.of_N (q * 2 ^ (k + 3)))) (Z_to_bv 64 (Z.of_N (2 ^ (k + 3)))) =
  Z_to_bv 64 (Z.of_N (block_value q k)).
Proof.
  intros B. unfold block_value in *. rewrite !N.pow_add_r in *. change (2 ^ 3) with 8. change (2 ^ 1) with 2 in *.
  assert (P : 0 < 2 ^ k) by (apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
  assert (W : forall x, (0 <= x < 2 ^ 64)%Z -> bv_unsigned (Z_to_bv 64 x) = x)
    by exact (Z_to_bv_small 64).
  assert (H : forall x n, (0 <= x < 2 ^ 64)%Z -> (0 <= n < 64)%Z ->
    bv_unsigned (bv_shiftr (Z_to_bv 64 x) (Z_to_bv 64 n)) = (x / 2 ^ n)%Z)
    by (intros x n X N; rewrite bv_shiftr_unsigned, !W, Z.shiftr_div_pow2 by lia; reflexivity).
  apply bv_eq. rewrite W by lia.
  transitivity (Z.lor (Z.of_N (q * (2 ^ k * 8)) / 2 ^ 2) (bv_wrap 64 (Z.of_N (2 ^ k * 8) / 2 ^ 3 + (2 ^ 64 - 1)))).
  { rewrite <- !H by lia. reflexivity. }
  replace (Z.of_N (q * (2 ^ k * 8)) / 2 ^ 2)%Z with (Z.of_N q * 2 ^ (Z.of_N k + 1) + 0)%Z
    by (rewrite Z.pow_add_r by lia; change (2 ^ 2)%Z with 4%Z; Z.to_euclidean_division_equations; lia).
  replace (Z.of_N (2 ^ k * 8) / 2 ^ 3 + (2 ^ 64 - 1))%Z with (2 ^ Z.of_N k - 1 + 1 * bv_modulus 64)%Z
    by (change (2 ^ 3)%Z with 8%Z; change (bv_modulus 64) with (2 ^ 64)%Z; Z.to_euclidean_division_equations; lia).
  rewrite bv_wrap_add_modulus, bv_wrap_small by (change (bv_modulus 64) with (2 ^ 64)%Z; lia).
  replace (Z.of_N (q * (2 ^ k * 2) + 2 ^ k - 1)) with (Z.of_N q * 2 ^ (Z.of_N k + 1) + (2 ^ Z.of_N k - 1))%Z
    by (rewrite Z.pow_add_r by lia; lia).
  assert (L : (2 ^ Z.of_N k < 2 ^ (Z.of_N k + 1))%Z) by (apply Z.pow_lt_mono_r; lia).
  apply Z.bits_inj'. intros i I. rewrite Z.lor_spec, !joined_bit by lia.
  destruct (Z.ltb_spec i (Z.of_N k + 1)) as [J | J]; [rewrite Z.bits_0; reflexivity |].
  rewrite <- (Z.mod_small (2 ^ Z.of_N k - 1) (2 ^ (Z.of_N k + 1))), Z.mod_pow2_bits_high, orb_false_r by lia.
  reflexivity.
Qed.
(* The meaning, in the model's own functions. The value is also the only one that a write keeps and that describes e. *)
Theorem encode_exact e v :
  encode_region e = Some v <-> is_region e = true /\ value_kept v /\ Describes v e.
Proof.
  assert (G : forall q k, representable_region (napot_block q k) = true ->
    encode_region (napot_block q k) = Some (Z_to_bv 64 (Z.of_N (block_value q k)))).
  { intros q k R. unfold encode_region. rewrite R. f_equal. apply address_number, block_bound.
    apply representable_exact in R as [I _]. exact I. }
  split.
  - intros E. destruct (representable_region e) eqn:R; [| unfold encode_region in E; rewrite R in E; discriminate].
    pose proof (proj1 (representable_exact e) R) as [I _]. split; [exact I |].
    destruct (region_block e R) as (q & k & ->). rewrite (G q k R) in E. injection E as <-.
    pose proof (block_bound q k I) as B. assert (W := proj1 (word_number _ (block_value q k) ltac:(lia)) eq_refl).
    split; [apply kept_exact; lia | apply described_block; [exact I | eauto]].
  - intros (I & K & D). assert (R : representable_region e = true) by (apply representable_exact; eauto).
    apply described_block in D as (q & k & W & ->); [| exact I]. rewrite (G q k R). f_equal. symmetry.
    apply word_number; [apply block_bound in I; lia | exact W].
Qed.
(* Every entry that a role needs in a layout that fits has both: a byte with mode NAPOT and an address value. *)
Theorem needed_encoded f L r p : Fits f L ->
  config_for r p = Z_to_bv 8 0 \/ napot_mode (config_for r p) /\ exists v, encode_region (place_of L p) = Some v.
Proof.
  intros F. destruct (needed_entry f L r p F) as [E | [M R]]; [left; exact E | right]. split; [exact M |].
  unfold encode_region. rewrite R. eauto.
Qed.

Print Assumptions encoder_answers.
Print Assumptions address_number.
Print Assumptions encode_exact.
Print Assumptions needed_encoded.
