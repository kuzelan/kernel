(* K1.11. The linked words and an instance of the entry conditions at each base. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K05 Require Import Effects.
From K11 Require Import Shared.
From K1 Require Import Windows Masked Unlocked Packed Placed.
From K1 Require Import CommitCode CommitStart CommitFiles CommitSamples CommitRuns.
Import ListNotations.
Local Open Scope Z_scope.

Theorem commit_linked : commit_linked_entry = 0x80000000 /\ commit_high_entry = 0x87dfff24 /\
  commit_linked_bytes = commit_high_bytes /\ length commit_linked_bytes = 220%nat /\
  forall b bytes mem, In (b, bytes) linked_commits -> file_placed mem b bytes -> commit_at mem b.
Proof.
  do 4 (split; [reflexivity |]). intros b bytes mem F P.
  assert (b mod 4 = 0 /\ 0x80000000 <= b /\ b + 220 <= 0x87e00000 /\ bytes = commit_linked_bytes)
    as (D & L & H & ->).
  { destruct F as [F | [F | []]]; injection F as <- <-; repeat split; discriminate. }
  split; [exact D |]. split; [exact L |]. split; [exact H |]. intros k K.
  assert (E : forall o, 0 <= o < 220 -> mem (b + o) = Z_to_bv 8 (nth (Z.to_nat o) commit_linked_bytes 0)).
  { intros o O. rewrite <- (Z2Nat.id o) at 1 by lia. apply P, nth_error_nth'. change (length _) with 220%nat. lia. }
  unfold read_le32. rewrite <- !Z.add_assoc, !E by lia. clear - K.
  do 55 (destruct k as [| k]; [reflexivity |]). lia.
Qed.

(* The four bytes at the old vector lie outside both copies of the routine. *)
Theorem commit_witness b bytes : In (b, bytes) linked_commits ->
  Fits adjacent_footprint adjacent_layout /\
  commit_entry adjacent_layout (sample_memory b bytes) (commit_first b) b (b + 256) (Z_to_bv 64 1) /\
  unlocked (commit_first b) /\ forall j, clocked ((fun _ : Z => []) j).
Proof.
  intros F. split; [exact adjacent_fit |]. split.
  - split.
    + destruct commit_linked as (_ & _ & _ & _ & P). apply (P _ _ _ F).
      intros k x N. unfold sample_memory. destruct ((_ <=? _) && (_ <? _))%bool eqn:E.
      * apply Bool.andb_true_iff in E as [L H]. apply Z.leb_le in L. apply Z.ltb_lt in H.
        assert (K : (k < length bytes)%nat) by (apply nth_error_Some; congruence).
        unfold sample_vector in *. destruct F as [F | [F | []]]; injection F as <- <-;
          change (length _) with 220%nat in K; unfold commit_linked_entry, commit_high_entry in *; lia.
      * exact (alone_placed b bytes k x N).
    + split; [constructor; first [reflexivity | apply bv_eq; reflexivity] |].
      split; [reflexivity |]. split; [|split; [|split; [reflexivity |]]].
      1-2: destruct F as [F | [F | []]]; injection F as <- <-; repeat split; discriminate.
      intros i I. assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) as E by lia.
      repeat destruct E as [-> | E]; [.. | subst i]; reflexivity.
  - split; [|intros j r []]. intros i I. change sys_pmp_count with 16 in I. each_slot i I; reflexivity.
Qed.

Print Assumptions commit_linked.
Print Assumptions commit_witness.
