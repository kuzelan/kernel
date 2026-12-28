(* K0.12. The integer registers by number. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access.
From K12 Require Import Supply.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The 31 integer registers by number. Number 0 reads as zero. *)
Definition gprs : list register_bitvector_64 := [x1; x2; x3; x4; x5; x6; x7; x8; x9; x10; x11; x12; x13; x14; x15; x16;
  x17; x18; x19; x20; x21; x22; x23; x24; x25; x26; x27; x28; x29; x30; x31].
Notation gpr k := (R_bitvector_64 (nth (Z.to_nat k - 1) gprs x1)).
Definition held s k : bv 64 := if k =? 0 then Z_to_bv 64 0 else register_lookup (gpr k) s.
Definition put_gpr k (v : bv 64) : list update := if k =? 0 then [] else [put_reg (gpr k) v].
Definition cost k : nat := if k =? 0 then 0 else 1.
Definition numbered k := Regidx (Z_to_bv 5 k).
Lemma small_number k : 0 <= k < 32 -> uint (a := 5) (Z_to_bv 5 k) = k.
Proof.
  intro K. change (Z.of_N (Z.to_N (bv_unsigned (Z_to_bv 5 k))) = k). rewrite Z_to_bv_small by exact K. lia.
Qed.
Lemma numbers k : 0 <= k < 32 -> In k (map Z.of_nat (seq 0 32)).
Proof. intro K. apply in_map_iff. exists (Z.to_nat k). split; [lia | apply in_seq; lia]. Qed.
Local Ltac each K := apply numbers in K; cbn [map seq In] in K; repeat destruct K as [<- | K]; [.. | contradiction].
Local Ltac to_gpr t := eval lazy -[bv_add] in t.
Lemma gpr_read mem s k : 0 <= k < 32 -> Does mem s (rX_bits (numbered k)) (held s k) [] [] (cost k).
Proof.
  intro K. unfold numbered, rX_bits. rewrite small_number by exact K. each K; [apply does_done; apply bv_eq;
    reflexivity |..].
  all: head_does to_gpr; lazymatch goal with |- Does _ _ (Next (RegRead ?r _) _) _ _ _ _ => eapply (does_read _ _ r)
         end;
    [reflexivity |]; apply does_done; reflexivity.
Qed.
Lemma gpr_write mem s k v : 0 <= k < 32 -> Does mem s (wX_bits (numbered k) v) tt (put_gpr k v) [] (cost k).
Proof.
  intro K. unfold numbered, wX_bits. rewrite small_number by exact K. each K; [apply does_done; reflexivity |..].
  all: head_does to_gpr; lazymatch goal with |- Does _ _ (Next (RegWrite ?r _ ?v) _)
         _ _ _ _ => eapply (does_write _ _ r v) end;
    [reflexivity |]; apply does_done; reflexivity.
Qed.
(* A register that is none of these keeps its value. *)
Definition no_gpr r := forallb (fun x => negb (register_beq r (R_bitvector_64 x))) gprs = true.
Lemma gpr_apart r k v s : no_gpr r -> 0 <= k < 32 -> register_lookup r (updated (put_gpr k v) s) = register_lookup r s.
Proof.
  intros N K. unfold put_gpr. destruct (Z.eqb_spec k 0) as [| Z]; [reflexivity |].
  cbn [updated List.fold_left projT1 projT2 put_reg].
  apply irrelevant_register_set. unfold no_gpr in N. rewrite forallb_forall in N. apply Bool.negb_true_iff, N, nth_In.
  cbn [gprs List.length]. lia.
Qed.
(* An integer register after a write to one of them. *)
Lemma gpr_after j k v s : 0 <= j < 32 -> 0 <= k < 32 -> held (updated (put_gpr k v) s) j = if (j =? k)
  && negb (k =? 0) then v else held s j.
Proof.
  intros J K. unfold put_gpr. destruct (Z.eqb_spec k 0) as [| Z]; [rewrite Bool.andb_false_r; reflexivity |].
  cbn [updated List.fold_left projT1 projT2 put_reg negb]. rewrite Bool.andb_true_r. unfold held.
  destruct (Z.eqb_spec j k) as [-> | D]; [rewrite (proj2 (Z.eqb_neq k 0) Z); exact (register_lookup_set (gpr k) s v) |].
  destruct (Z.eqb_spec j 0) as [| Y]; [reflexivity |]. apply (irrelevant_register_set (gpr j) (gpr k)).
  each J; [contradiction |..]; each K; try contradiction; reflexivity.
Qed.
(* Any other write leaves the integer registers as they were. *)
Lemma held_apart r v s k : no_gpr r -> 0 <= k < 32 -> held (register_set r v s) k = held s k.
Proof.
  intros N K. unfold held. destruct (Z.eqb_spec k 0) as [| Z]; [reflexivity |].
  apply (irrelevant_register_set (gpr k) r).
  unfold no_gpr in N. rewrite forallb_forall in N.
  assert (register_beq r (gpr k) = false) as B by (apply Bool.negb_true_iff, N, nth_In; cbn [gprs List.length]; lia).
  destruct r; try reflexivity. cbn [register_beq] in B |- *.
  apply Bool.not_true_iff_false. rewrite register_bitvector_64_beq_iff. intros <-.
  rewrite register_bitvector_64_beq_refl in B. discriminate.
Qed.

Print Assumptions small_number.
Print Assumptions numbers.
Print Assumptions gpr_read.
Print Assumptions gpr_write.
Print Assumptions gpr_apart.
Print Assumptions gpr_after.
Print Assumptions held_apart.
