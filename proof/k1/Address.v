(* K1.1. Checked physical addresses. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
Import ListNotations.
Local Open Scope N_scope.

(* The first number that is no physical address. The width is the constant that the model itself uses. *)
Definition address_space : N := 2 ^ Z.to_N physaddr_bits.
(* The model keeps an address in 64 bits. This is the number that its protection check compares. *)
Definition address_value (p : physaddr) : N := Z.to_N (uint (bits_of_physaddr p)).
Definition physical_address (a : N) : option physaddr :=
  if a <? address_space then Some (Physaddr (Z_to_bv 64 (Z.of_N a))) else None.
Definition address_plus (p : physaddr) (n : N) : option physaddr := physical_address (address_value p + n).

(* The first address, one in RAM and the last. Then the number after the last, and the address in RAM with bit 56 and
   with bit 64 added. The control of K1.1 has to fail here. *)
Theorem address_answers :
  map (fun a => option_map address_value (physical_address a))
    [0; ram_base; address_space - 1; address_space; 2 ^ 56 + ram_base; 2 ^ 64 + ram_base] =
  [Some 0; Some ram_base; Some (address_space - 1); None; None; None].
Proof. vm_compute. reflexivity. Qed.

Theorem address_width : address_space = 2 ^ 56.
Proof. reflexivity. Qed.
Lemma address_value_bits w : address_value (Physaddr w) = Z.to_N (bv_unsigned w).
Proof. change (Z.to_N (Z.of_N (Z.to_N (bv_unsigned w))) = Z.to_N (bv_unsigned w)). apply N2Z.id. Qed.
Theorem physical_exact a p : physical_address a = Some p <-> a < address_space /\ address_value p = a.
Proof.
  assert (V : a < address_space -> address_value (Physaddr (Z_to_bv 64 (Z.of_N a))) = a).
  { change address_space with 0x100000000000000. intros A. rewrite address_value_bits, Z_to_bv_unsigned.
    rewrite bv_wrap_small by (change (bv_modulus 64) with 0x10000000000000000%Z; lia). lia. }
  unfold physical_address. destruct (N.ltb_spec a address_space) as [A | A]; [| split; [discriminate | lia]].
  split; [intros [= <-]; auto | intros [_ E]]. f_equal. destruct p as [w].
  rewrite <- (V A), !address_value_bits in E. f_equal. apply bv_eq.
  apply Z2N.inj in E; [symmetry; exact E | apply bv_unsigned_in_range ..].
Qed.
Theorem physical_total a : (exists p, physical_address a = Some p) <-> a < address_space.
Proof.
  split; [intros [p P]; apply physical_exact in P; tauto | intros A].
  unfold physical_address. rewrite (proj2 (N.ltb_lt _ _) A). eauto.
Qed.
Theorem plus_exact p n q :
  address_plus p n = Some q <-> address_value p + n < address_space /\ address_value q = address_value p + n.
Proof. exact (physical_exact _ _). Qed.

(* Why the bound is 2^56 and not 2^64. The model's protection check tells a and 2^56 + a apart, but its write to a PMP
   address register does not. For 4 KiB at a = 0x80000000 the register value is 0x200001ff. These are evaluations, no
   claim about an encoder. *)
Theorem high_bit_compared previous :
  let answer a :=
    pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 1) (Z_to_bv 8 0x18) (Z_to_bv 64 0x200001ff) previous in
  answer 0x80000000%Z = Interface.Ret PMP_Match /\ answer (2 ^ 56 + 0x80000000)%Z = Interface.Ret PMP_NoMatch.
Proof. split; reflexivity. Qed.
Theorem high_bit_dropped :
  let stored v := bv_unsigned (pmpWriteAddr false false (Z_to_bv 64 0) (Z_to_bv 64 v)) in
  stored 0x200001ff%Z = 0x200001ff%Z /\ stored (2 ^ 54 + 0x200001ff)%Z = 0x200001ff%Z.
Proof. vm_compute. split; reflexivity. Qed.

Print Assumptions address_answers.
Print Assumptions address_width.
Print Assumptions address_value_bits.
Print Assumptions physical_exact.
Print Assumptions physical_total.
Print Assumptions plus_exact.
Print Assumptions high_bit_compared.
Print Assumptions high_bit_dropped.
