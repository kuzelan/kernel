(* K1.11. The wrapper occupies the 22 words immediately before switch_window. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K1 Require Import Representable Rights Slots Masked Unlocked Packed SwitchCode PmpCalls.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition commit_words : list Z :=
  [0x34001073; 0x00000317; 0x05030313; 0x30531073; 0x00008313; 0x000023b7; 0xb1d38393; 0x00100e13;
   0x03c28263; 0x01039393; 0x00200e13; 0x01c28c63; 0x191923b7; 0xb1d38393; 0x02039393; 0x00300e13;
   0x01c29a63; 0x00038293; 0x010000ef; 0x340e1073; 0x00030067; 0x0000006f] ++ switch_words.
Definition commit_at mem b := b mod 4 = 0 /\ 0x80000000 <= b /\ b + 220 <= 0x87e00000 /\
  forall k, (k < 55)%nat -> read_le32 mem (b + 4 * Z.of_nat k) = nth k commit_words 0.

Definition commit_instructions : list instruction :=
  let add d r v := ITYPE (Z_to_bv 12 v, xreg r, xreg d, ADDI) in
  let test delta op := BTYPE (Z_to_bv 13 delta, xreg 28, xreg 5, op) in
  let mark r := CSRReg (Z_to_bv 12 0x340, xreg r, xreg 0, CSRRW) in
  [mark 0; UTYPE (Z_to_bv 20 0, xreg 6, AUIPC); add 6 6 80;
   CSRReg (Z_to_bv 12 0x305, xreg 6, xreg 0, CSRRW); add 6 1 0;
   UTYPE (Z_to_bv 20 2, xreg 7, LUI); add 7 7 (-1251); add 28 0 1; test 36 BEQ;
   SHIFTIOP (Z_to_bv 6 16, xreg 7, xreg 7, SLLI); add 28 0 2; test 24 BEQ;
   UTYPE (Z_to_bv 20 0x19192, xreg 7, LUI); add 7 7 (-1251);
   SHIFTIOP (Z_to_bv 6 32, xreg 7, xreg 7, SLLI); add 28 0 3; test 20 BNE;
   add 5 7 0; JAL (Z_to_bv 21 16, xreg 1); mark 28; JALR (Z_to_bv 12 0, xreg 6, xreg 0);
   jump_by 0] ++ switch_instructions.
Definition commit_word k := nth k commit_words 0.
Definition commit_instruction k := nth k commit_instructions (jump_by 0).

(* Decode just the wrapper. The tail already has a proof for every word. *)
Lemma commit_encodes k : (k < 55)%nat -> Encodes (commit_word k) (commit_instruction k).
Proof.
  intros K. destruct (Nat.lt_ge_cases k 22) as [H|H].
  - assert (Forall (fun j => Encodes (commit_word j) (commit_instruction j)) (seq 0 22)) as E.
    { repeat constructor; vm_compute; repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal]. }
    rewrite Forall_forall in E. apply E. apply in_seq. lia.
  - replace k with (22 + (k - 22))%nat by lia. apply (switch_encodes (k - 22)%nat). lia.
Qed.

Lemma commit_place mem b k : commit_at mem b -> (k < 55)%nat ->
  InRam (b + 4 * Z.of_nat k) /\ Encodes (commit_word k) (commit_instruction k) /\
  read_le32 mem (b + 4 * Z.of_nat k) = commit_word k.
Proof.
  intros (D & L & H & W) K.
  destruct (pmp_in_place b 55 commit_word commit_instruction k (conj D (conj L H)) commit_encodes K) as [A E].
  exact (conj A (conj E (W k K))).
Qed.

Lemma commit_switch_at mem b : commit_at mem b -> switch_at mem (b + 88).
Proof.
  intros (D & L & H & W). split.
  - unfold switch_base. Z.to_euclidean_division_equations. lia.
  - intros k K. replace (b + 88 + 4 * Z.of_nat k) with (b + 4 * Z.of_nat (22 + k)) by lia.
    exact (W (22 + k)%nat ltac:(lia)).
Qed.

Print Assumptions commit_encodes.
Print Assumptions commit_place.
Print Assumptions commit_switch_at.
