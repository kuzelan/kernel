(* K1.10. The linked words and the entry conditions of the first run. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K05 Require Import Effects.
From K11 Require Import Shared.
From K12 Require Import Registers.
From K1 Require Import Priority Windows Masked Unlocked Packed Placed.
From K1 Require Import SwitchCode SwitchCheck Switch SwitchRole SwitchFiles SwitchRuns.
Import ListNotations.
Local Open Scope Z_scope.

(* Only the 132 bytes of the file have to be present. *)
Theorem switch_linked : switch_linked_entry = 0x80000000 /\ switch_high_entry = 0x87dfff7c /\
  switch_linked_bytes = switch_high_bytes /\ length switch_linked_bytes = 132%nat /\
  forall b bytes mem, In (b, bytes) linked_switches -> file_placed mem b bytes -> switch_at mem b.
Proof.
  do 4 (split; [reflexivity |]). intros b bytes mem F P.
  assert (switch_base b /\ bytes = switch_linked_bytes) as [B ->].
  { destruct F as [F | [F | []]]; injection F as <- <-; repeat split; discriminate. }
  split; [exact B |]. intros k K.
  assert (E : forall o, 0 <= o < 132 -> mem (b + o) = Z_to_bv 8 (nth (Z.to_nat o) switch_linked_bytes 0)).
  { intros o O. rewrite <- (Z2Nat.id o) at 1 by lia. apply P, nth_error_nth'. change (length _) with 132%nat. lia. }
  unfold read_le32. rewrite <- !Z.add_assoc, !E by lia. clear - K.
  do 33 (destruct k as [| k]; [reflexivity |]). lia.
Qed.

(* Run 1 switches from S to A, with the timer enabled and due, and no clock writes. *)
Theorem switch_witness b bytes : In (b, bytes) linked_switches ->
  Fits adjacent_footprint adjacent_layout /\
  switch_ready (file_alone b bytes) (switch_first b) b (b + 256) /\
  switch_args (switch_first b) (switch_bytes adjacent_layout RoleA) (switch_values adjacent_layout) /\
  forall j, clocked ((fun _ : Z => []) j).
Proof.
  intros F. split; [exact adjacent_fit |]. split.
  - destruct switch_linked as (_ & _ & _ & _ & P).
    split; [exact (P b bytes _ F (alone_placed b bytes)) |]. split.
    + constructor; first [reflexivity | apply bv_eq; reflexivity].
    + split.
      * intros i I. change sys_pmp_count with 16 in I. each_slot i I; reflexivity.
      * split; [reflexivity |]. destruct F as [F | [F | []]]; injection F as <- <-; repeat split; discriminate.
  - split; [split | intros j r []].
    + set (s := pmp_state (role_entries adjacent_layout RoleA)).
      replace (held (switch_first b) 5) with (packed_bytes s 0) by (apply bv_eq; reflexivity).
      exact (proj1 (bytes_read (file_alone b bytes) s 0 ltac:(lia))).
    + intros i I. assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) as E by lia.
      repeat destruct E as [-> | E]; [.. | subst i]; reflexivity.
Qed.

Print Assumptions switch_linked.
Print Assumptions switch_witness.
