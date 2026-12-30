(* K1.4. Which regions can one NAPOT entry describe exactly? *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
From K1 Require Import Address Region Napot.
Import ListNotations.
Local Open Scope N_scope.

(* At least 8 bytes, a power of two and a multiple of it as start. is_region has the upper bound, 2^56. *)
Definition representable_region (e : Extent) : bool :=
  is_region e && (8 <=? extent_size e) && (extent_size e =? 2 ^ N.log2 (extent_size e)) &&
  (extent_start e mod extent_size e =? 0).

(* The nine cases of the specification: the smallest region, two pages and the largest region. Then 4 KiB one grain off
   and half its size off, 4 bytes, 12 KiB at a multiple of 12 KiB, and 2^57 bytes. The five controls of K1.4 have to
   fail here. *)
Theorem representable_answers :
  map representable_region
    [extent ram_base 8; extent ram_base 4096; extent (address_space - 4096) 4096; extent 0 address_space;
     extent (ram_base + 4100) 4096; extent (ram_base + 2048) 4096; extent ram_base 4;
     extent (ram_base + 4096) 12288; extent 0 (2 ^ 57)] =
  [true; true; true; true; false; false; false; false; false].
Proof. vm_compute. reflexivity. Qed.

(* The meaning, in the model's own functions. A write leaves v in a register that nothing locks. *)
Definition value_kept (v : mword 64) : Prop := forall old, pmpWriteAddr false false old v = v.
(* A NAPOT entry with v matches the accesses that lie in e, and does not match those with no byte in e. *)
Definition Describes (v : mword 64) (e : Extent) : Prop :=
  forall c p width previous, napot_mode c -> 0 < Z.to_N (uint width) -> exists answer,
    pmpMatchAddr p width c v previous = Interface.Ret answer /\
    (answer = PMP_Match <-> forall j, j < Z.to_N (uint width) -> in_extent e (address_value p + j)) /\
    (answer = PMP_NoMatch <-> forall j, j < Z.to_N (uint width) -> ~ in_extent e (address_value p + j)).

Theorem kept_exact v : value_kept v <-> (bv_unsigned v < 2 ^ 54)%Z.
Proof.
  assert (K : forall old, bv_unsigned (pmpWriteAddr false false old v) = (bv_unsigned v mod 2 ^ 54)%Z).
  { intros old. change (pmpWriteAddr false false old v) with (bv_zero_extend 64 (bv_extract 0 54 v)).
    rewrite bv_zero_extend_unsigned, bv_extract_unsigned by discriminate. reflexivity. }
  pose proof (bv_unsigned_in_range _ v) as R. split.
  - intros H. rewrite <- (H v), K. apply Z.mod_pos_bound. reflexivity.
  - intros H old. apply bv_eq. rewrite K. apply Z.mod_small. lia.
Qed.
(* The model's check uses what this read returns. With its grain of 4 bytes that is the register itself. *)
Theorem read_unmasked i : pmpReadAddrReg i = (Defs.bind (Defs.read_reg pmpcfg_n) (fun _ =>
  Defs.bind (Defs.read_reg pmpaddr_n) (fun w => Interface.Ret (vec_access_dec w i))) : M (mword 64)).
Proof. reflexivity. Qed.

Lemma block_describes q k : block_value q k < 2 ^ 64 - 1 ->
  Describes (Z_to_bv 64 (Z.of_N (block_value q k))) (extent (q * 2 ^ (k + 3)) (2 ^ (k + 3))).
Proof.
  intros B c p width previous C W. eexists. split; [apply napot_range; assumption |].
  pose proof (range_bytes (extent (q * 2 ^ (k + 3)) (2 ^ (k + 3))) (address_value p) (Z.to_N (uint width))
    ltac:(cbn; apply N.neq_0_lt_0, N.pow_nonzero; discriminate) W) as G.
  cbn [extent_start extent_size] in G. rewrite Z2N.id in G by lia.
  replace ((q + 1) * 2 ^ (k + 3)) with (q * 2 ^ (k + 3) + 2 ^ (k + 3)) by lia.
  replace (uint (bits_of_physaddr p)) with (Z.of_N (address_value p)) by (apply Z2N.id, N2Z.is_nonneg). exact G.
Qed.
(* Loads of one byte already tell which bytes v describes. *)
Lemma describes_byte v e a : Describes v e -> a < 2 ^ 64 ->
  in_extent e a <-> pmpMatchAddr (Physaddr (Z_to_bv 64 (Z.of_N a))) (Z_to_bv 64 1) (Z_to_bv 8 0x18) v (Z_to_bv 64 0) =
    Interface.Ret PMP_Match.
Proof.
  intros D A. destruct (D (Z_to_bv 8 0x18) (Physaddr (Z_to_bv 64 (Z.of_N a))) (Z_to_bv 64 1) (Z_to_bv 64 0))
    as (answer & -> & M & _); [reflexivity | reflexivity |].
  change (Z.to_N (uint (a := 64) (Z_to_bv 64 1))) with 1 in M.
  rewrite address_value_bits, Z_to_bv_unsigned, bv_wrap_small, N2Z.id in M
    by (change (bv_modulus 64) with (2 ^ 64)%Z; lia).
  transitivity (answer = PMP_Match); [rewrite M | split; congruence]. split.
  - intros I j J. replace (a + j) with a by lia. exact I.
  - intros I. specialize (I 0 eq_refl). rewrite N.add_0_r in I. exact I.
Qed.
Theorem representable_exact e :
  representable_region e = true <-> is_region e = true /\ exists v, value_kept v /\ Describes v e.
Proof.
  assert (O : forall k, 0 < 2 ^ k) by (intros k; apply N.neq_0_lt_0, N.pow_nonzero; discriminate).
  assert (T : forall k, 2 ^ (k + 3) = 8 * 2 ^ k /\ 2 ^ (k + 1) = 2 * 2 ^ k) by (intros k; rewrite !N.pow_add_r; lia).
  assert (E : is_region e = true -> extent_start e + extent_size e <= 2 ^ 56 /\ 0 < extent_size e)
    by (unfold is_region, extent_end; rewrite andb_true_iff, N.ltb_lt, N.leb_le, address_width; lia).
  change (2 ^ 56) with (4 * 2 ^ 54) in E.
  unfold representable_region. rewrite !andb_true_iff, N.leb_le, !N.eqb_eq. split.
  - intros [[[R S] P] A]. split; [exact R |]. destruct (E R) as [H _].
    set (k := N.log2 (extent_size e) - 3). set (q := extent_start e / extent_size e).
    assert (N.log2 (extent_size e) = k + 3) as K
      by (pose proof (N.log2_le_mono _ _ S) as L; change (N.log2 8) with 3 in L; unfold k; lia).
    rewrite K in P. assert (extent_start e = q * extent_size e) as Q
      by (pose proof (N.div_mod' (extent_start e) (extent_size e)); unfold q; lia).
    destruct (T k) as [T3 T1]. specialize (O k). assert (B : block_value q k < 2 ^ 54)
      by (unfold block_value; rewrite T1; rewrite Q, P, T3 in H; nia).
    exists (Z_to_bv 64 (Z.of_N (block_value q k))). split.
    + apply kept_exact. rewrite Z_to_bv_unsigned, bv_wrap_small by (change (bv_modulus 64) with (2 ^ 64)%Z; lia). lia.
    + replace e with (extent (q * 2 ^ (k + 3)) (2 ^ (k + 3))); [apply block_describes; lia |].
      destruct e as [s n]. cbn [extent_start extent_size] in *. congruence.
  - intros [R [v [K D]]]. destruct (E R) as [H H']. apply kept_exact in K. pose proof (bv_unsigned_in_range _ v) as V.
    destruct (block_exists (Z.to_N (bv_unsigned v))) as (q & k & W). destruct (T k) as [T3 T1]. specialize (O k).
    assert (B : block_value q k < 2 ^ 54) by lia. set (m := 2 ^ (k + 3)) in *.
    assert (D' : Describes v (extent (q * m) m)).
    { replace v with (Z_to_bv 64 (Z.of_N (block_value q k))); [apply block_describes; lia |].
      apply bv_eq. rewrite <- W, Z2N.id, Z_to_bv_unsigned by lia. apply bv_wrap_small. exact V. }
    assert (X : q * m + m <= 8 * 2 ^ 54) by (unfold block_value in B; rewrite T1 in B; rewrite T3; nia).
    (* The region and the block have the same bytes, so they have the same first and last one. *)
    assert (I : forall a, a < 2 ^ 64 -> in_extent e a <-> in_extent (extent (q * m) m) a)
      by (intros a A; rewrite (describes_byte v _ a D A), (describes_byte v _ a D' A); reflexivity).
    unfold in_extent in I. cbn [extent_start extent_size] in I.
    assert (extent_start e = q * m /\ extent_size e = m) as [-> ->].
    { pose proof (I (extent_start e)). pose proof (I (q * m)). pose proof (I (extent_start e + extent_size e - 1)).
      pose proof (I (q * m + m - 1)). lia. }
    repeat split; [exact R | lia | unfold m; rewrite N.log2_pow2 by lia; reflexivity | apply N.Div0.mod_mul].
Qed.

(* Every window of every layout that fits. A part that is no window needs no entry. *)
Theorem window_representable f L p : Fits f L -> is_window p = true -> representable_region (place_of L p) = true.
Proof.
  intros F W. pose proof F as (_ & _ & _ & _ & G). destruct (G p W) as (S & P & A). unfold representable_region.
  rewrite (part_region f L p F) by lia. unfold part_size, part_start in *.
  rewrite !andb_true_iff, N.leb_le, !N.eqb_eq. auto.
Qed.
(* 4 KiB at 0x80001004, one grain off, with the low ones set in the word number of its start or added to it. *)
Theorem misaligned_values :
  representable_region (extent 0x80001004 4096) = false /\
  N.lor (0x80001004 / 4) 0x1ff = 0x200005ff /\ Describes (Z_to_bv 64 0x200005ff) (extent 0x80001000 4096) /\
  0x80001004 / 4 + 0x1ff = 0x20000600 /\ Describes (Z_to_bv 64 0x20000600) (extent 0x80001800 8).
Proof.
  split; [reflexivity |]. split; [reflexivity |]. split; [exact (block_describes 0x80001 9 eq_refl) |].
  split; [reflexivity | exact (block_describes 0x10000300 0 eq_refl)].
Qed.
(* The whole address space has a value. A write keeps the last value below 2^54 too, but that describes 2^57 bytes. *)
Theorem largest_values :
  value_kept (Z_to_bv 64 (2 ^ 53 - 1)) /\ Describes (Z_to_bv 64 (2 ^ 53 - 1)) (extent 0 (2 ^ 56)) /\
  value_kept (Z_to_bv 64 (2 ^ 54 - 1)) /\ Describes (Z_to_bv 64 (2 ^ 54 - 1)) (extent 0 (2 ^ 57)).
Proof.
  split; [apply kept_exact; reflexivity |]. split; [exact (block_describes 0 53 eq_refl) |].
  split; [apply kept_exact; reflexivity | exact (block_describes 0 54 eq_refl)].
Qed.

Print Assumptions representable_answers.
Print Assumptions kept_exact.
Print Assumptions read_unmasked.
Print Assumptions block_describes.
Print Assumptions describes_byte.
Print Assumptions representable_exact.
Print Assumptions window_representable.
Print Assumptions misaligned_values.
Print Assumptions largest_values.
