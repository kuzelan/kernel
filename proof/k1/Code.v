(* K1.8. The words and the instructions of the routine that programs one slot, for each of the 16 slots. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K1 Require Import Representable Rights Slots Masked Unlocked Packed.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The words and instructions for the slot i. A shift and the number of a register are part of the word. *)
Definition slot_code (i : Z) : list (Z * instruction) :=
  let k := i mod 8 in
  let bytes := (if i <? 8 then 0x3a0 else 0x3a2) * 2 ^ 20 in
  let address := (0x3b0 + i) * 2 ^ 20 in
  [(0x0ff00293, ITYPE (Z_to_bv 12 255, xreg 0, xreg 5, ADDI));
   (0x00029293 + 8 * k * 2 ^ 20, SHIFTIOP (Z_to_bv 6 (8 * k), xreg 5, xreg 5, SLLI));
   (0x00059313 + 8 * k * 2 ^ 20, SHIFTIOP (Z_to_bv 6 (8 * k), xreg 11, xreg 6, SLLI));
   (0x0002b073 + bytes, switch_off i);
   (0x00051073 + address, put_address i);
   (0x00032073 + bytes, switch_on i);
   (0x000023f3 + bytes, get_bytes i);
   (0x0053f3b3, RTYPE (xreg 5, xreg 7, xreg 7, AND));
   (0x00639863, BTYPE (Z_to_bv 13 16, xreg 6, xreg 7, BNE));
   (0x000023f3 + address, get_address i);
   (0x00a39463, BTYPE (Z_to_bv 13 8, xreg 10, xreg 7, BNE));
   (0x00008067, JALR (Z_to_bv 12 0, xreg 1, xreg 0));
   (0x0000006f, jump_by 0)].
Local Ltac encodes :=
  constructor; vm_compute; repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Lemma slot_encodes i : 0 <= i < 16 -> Forall (fun '(w, inst) => Encodes w inst) (slot_code i).
Proof. intros I. each_slot i I; repeat constructor; encodes. Qed.
(* The words in memory, at an admitted base. *)
Definition slot_base (b : Z) : Prop := b mod 4 = 0 /\ 0x80000000 <= b /\ b + 52 <= 0x87e00000.
Definition Code_at (mem : ram) (b i : Z) : Prop :=
  slot_base b /\ forall k w inst, nth_error (slot_code i) k = Some (w, inst) -> read_le32 mem (b + 4 * Z.of_nat k) = w.

Print Assumptions slot_encodes.
