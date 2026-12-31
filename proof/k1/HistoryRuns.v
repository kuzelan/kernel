(* K1.12. Keep the state between switches. A failure leaves the suffix unserved. *)
From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K06 Require Import Replies.
From K1 Require Import CommitSamples.
Import ListNotations.
Local Open Scope Z_scope.

(* Zero means no injection. Allow 53 calls even for a wrong number. *)
Fixpoint sample_history b mem s (requests : list (Z * nat)) :=
  match requests with
  | [] => []
  | (x, k) :: rest =>
    let u := updated [put_reg PC (Z_to_bv 64 b); put_reg x1 (Z_to_bv 64 (b + 256)); put_reg x5 (Z_to_bv 64 x);
      put_reg mtvec (Z_to_bv 64 sample_vector)] s in
    let n := if x =? 1 then 45%nat else if x =? 2 then 48%nat else 53%nat in
    let result := match k with
    | O => sample_calls mem 0 (sample_first u) n
    | S _ => match sample_calls mem 0 (sample_first u) k with
      | Some q => option_map snd (sample_inject b mem (Z.of_nat k) q (n - k)%nat)
      | _ => None end end in
    match result with
    | Some y => let t := fst (fst y) in Some (sample_answer b y) ::
        (if sample_pc t =? b + 256 then sample_history b mem t rest else [])
    | None => [None] end
  end.

Definition history_samples '(b, bytes) :=
  let run := sample_history b (sample_memory b bytes) (sample_start b [] 0 0) in
  [run [(1,O); (3,O); (2,O); (1,O); (1,O)]; run [(1,O); (7,O); (2,O)];
   run [(1,O); (3,20%nat); (2,O)]; run [(1,O); (2^32 + 1,O)]].
Definition history_expected :=
  let a := 53000000 in let b := 530000 in let s := 5311 in
  let first := Some (256, 1, true, [0; a]) in let wrong := Some (84, 0, true, [a]) in
  [[first; Some (256, 3, true, [a; 0; s]); Some (256, 2, true, [s; 0; b]);
    Some (256, 1, true, [b; 0; a]); Some (256, 1, true, [a; 0; a])];
   [first; wrong]; [first; Some (84, 0, true, [a; 0])]; [first; wrong]].
Theorem history_answers : map history_samples linked_commits = [history_expected; history_expected].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions history_answers.
