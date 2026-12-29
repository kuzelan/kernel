(* K1.2. Checked regions. *)
From Stdlib Require Import NArith List Lia.
From stdpp Require Import base.
From Riscv Require Import rv64d_types.
From K11 Require Import Shared.
From K1 Require Import Address.
Import ListNotations.
Local Open Scope N_scope.

(* The end is a number and not an address. That of the last region is the end of the address space. *)
Definition extent_end (e : Extent) : N := extent_start e + extent_size e.
Definition is_region (e : Extent) : bool := (0 <? extent_size e) && (extent_end e <=? address_space).

(* One byte, the last page and the whole address space. Then no byte, one byte more than the last page has, and an end
   past 2^64. Both controls of K1.2 have to fail here. *)
Theorem region_answers :
  map is_region
    [extent ram_base 1; extent (address_space - 4096) 4096; extent 0 address_space;
     extent ram_base 0; extent (address_space - 4096) 4097; extent ram_base (2 ^ 64 - ram_base + 4096)] =
  [true; true; true; false; false; false].
Proof. vm_compute. reflexivity. Qed.

Theorem region_exact e :
  is_region e = true <-> (exists a, in_extent e a) /\ forall a, in_extent e a -> a < address_space.
Proof.
  unfold is_region, extent_end, in_extent. rewrite andb_true_iff, N.ltb_lt, N.leb_le. split.
  - intros [S E]. split; [exists (extent_start e); lia | intros a A; lia].
  - intros [[a A] B]. specialize (B (extent_start e + extent_size e - 1)). lia.
Qed.
(* The addresses inside a region are the declared ones: its start plus each offset below its size, without wrap. *)
Theorem region_bytes e : is_region e = true ->
  (forall j, j < extent_size e -> exists p, physical_address (extent_start e + j) = Some p) /\
  forall p, in_extent e (address_value p) <->
    exists j, j < extent_size e /\ physical_address (extent_start e + j) = Some p.
Proof.
  intros [_ B]%region_exact. unfold in_extent in *. split.
  - intros j J. apply physical_total, B. lia.
  - intros p. split.
    + intros A. exists (address_value p - extent_start e). split; [lia |].
      apply physical_exact. split; [apply B |]; lia.
    + intros [j [J [_ ->]%physical_exact]]. lia.
Qed.
(* A part of a layout that fits is a region unless it is empty, as Text, FixedData and KernelState can be. *)
Theorem part_region f L p : Fits f L -> 0 < part_size L p -> is_region (place_of L p) = true.
Proof.
  intros [_ [W _]] S. destruct (W p) as [_ [_ [_ E]]]. unfold part_start, part_size in *.
  assert (fdt < address_space) by reflexivity.
  unfold is_region, extent_end. rewrite andb_true_iff, N.ltb_lt, N.leb_le. lia.
Qed.

Print Assumptions region_answers.
Print Assumptions region_exact.
Print Assumptions region_bytes.
Print Assumptions part_region.
