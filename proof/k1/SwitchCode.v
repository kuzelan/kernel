(* K1.10. The words of the routine that installs a whole window, at every admitted base. *)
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

Definition switch_words : list Z :=
  [0x3a001073; 0x3a201073; 0x3b051073; 0x3b159073; 0x3b261073; 0x3b369073; 0x3b471073; 0x3b579073;
   0x3b681073; 0x3b789073; 0x3a029073; 0x3a0023f3; 0x04539863; 0x3a2023f3; 0x04039463; 0x3b0023f3;
   0x04a39063; 0x3b1023f3; 0x02b39c63; 0x3b2023f3; 0x02c39863; 0x3b3023f3; 0x02d39463; 0x3b4023f3;
   0x02e39063; 0x3b5023f3; 0x00f39c63; 0x3b6023f3; 0x01039863; 0x3b7023f3; 0x01139463; 0x00008067; 0x0000006f].
Definition switch_word k := nth k switch_words 0.
Definition switch_base b := b mod 4 = 0 /\ 0x80000000 <= b /\ b + 132 <= 0x87e00000.
Definition switch_at mem b := switch_base b /\ forall k, (k < 33)%nat ->
  read_le32 mem (b + 4 * Z.of_nat k) = switch_word k.

(* Each comparison branches to the last word. *)
Definition switch_instructions : list instruction :=
  let compare_at o r := BTYPE (Z_to_bv 13 (128 - o), xreg r, xreg 7, BNE) in
  let slots := [0; 1; 2; 3; 4; 5; 6; 7] in
  [CSRReg (bytes_csr 0, xreg 0, xreg 0, CSRRW); CSRReg (bytes_csr 8, xreg 0, xreg 0, CSRRW)] ++
  map (fun i => CSRReg (address_csr i, xreg (10 + i), xreg 0, CSRRW)) slots ++
  [CSRReg (bytes_csr 0, xreg 5, xreg 0, CSRRW);
   get_bytes 0; compare_at 48 5; get_bytes 8; compare_at 56 0] ++
  flat_map (fun i => [get_address i; compare_at (64 + 8 * i) (10 + i)]) slots ++
  [JALR (Z_to_bv 12 0, xreg 1, xreg 0); jump_by 0].
Definition switch_instruction k := nth k switch_instructions (jump_by 0).
Lemma switch_encodes k : (k < 33)%nat -> Encodes (switch_word k) (switch_instruction k).
Proof.
  intros K. assert (Forall (fun j => Encodes (switch_word j) (switch_instruction j)) (seq 0 33)) as E.
  { repeat constructor; vm_compute; repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal]. }
  rewrite Forall_forall in E. apply E. apply in_seq. lia.
Qed.

Print Assumptions switch_encodes.
