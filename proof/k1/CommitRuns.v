(* K1.11. Switch from S to A, inject at every boundary and start at each failure branch. *)
From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K06 Require Import Replies.
From K11 Require Import Shared.
From K1 Require Import SwitchRuns CommitSamples.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* Share the ordinary prefix up to each injection, including the one after the return. *)
Fixpoint sample_injections b mem i x n :=
  let row := option_map (fun '(resume, z) => (resume, sample_answer b z)) (sample_inject b mem i x n) in
  row :: match n with
  | O => []
  | S k => match sample_step mem i x with Some (y, _) => sample_injections b mem (i + 1) y k | _ => [] end
  end.

Definition sample_lock a s := updated
  [put_reg pmpcfg_n (vec_update_dec (register_lookup pmpcfg_n s) 15 (Z_to_bv 8 0x91));
   put_reg pmpaddr_n (vec_update_dec (register_lookup pmpaddr_n s) 15 (Z_to_bv 64 (a / 4)))] s.

(* Three bus counts distinguish a branch and two jumps from calls that trap before the fetch. *)
Definition sample_branch b mem '(d, lock) :=
  let s := updated [put_reg PC (Z_to_bv 64 (b + d)); put_reg x7 (Z_to_bv 64 (-1)); put_reg x28 (Z_to_bv 64 3);
    put_reg mtvec (Z_to_bv 64 (b + 84))] (sample_start b (switch_entries 0 RoleS) 0 7) in
  let t := if lock =? 0 then s else sample_lock (b + lock) s in
  match sample_step mem 0 (sample_first t) with
  | Some (x, u) => match sample_step mem 1 x with
    | Some (y, v) => match sample_step mem 2 y with
      | Some (z, w) => Some (sample_answer b z, [u; v; w]) | _ => None end
    | _ => None end
  | _ => None end.

Definition commit_first b := sample_start b (switch_entries 0 RoleS) 3 1.
Definition commit_samples '(b, bytes) :=
  let mem := sample_memory b bytes in
  let x := sample_first (commit_first b) in
  (option_map (sample_answer b) (sample_calls mem 0 x 45),
   sample_injections b mem 0 x 45,
   option_map (sample_answer b) (sample_calls mem 0 (sample_first (sample_lock (b + 88) (commit_first b))) 15),
   map (sample_branch b mem) (map (fun d => (d, 0)) [64; 136; 144; 152; 160; 168; 176; 184; 192; 200; 208] ++
     [(136, 136); (136, 216); (84, 84)])).

Definition commit_expected :=
  let s := [5311] in let so := [5311; 0] in let soa := [5311; 0; 53000000] in
  let done := (256, 1, true, soa) in let stop := (84, 0, true, s) in
  (Some done,
   List.repeat (Some (true, done)) 4 ++ List.repeat (Some (false, stop)) 8 ++
   List.repeat (Some (false, (84, 0, true, so))) 10 ++ List.repeat (Some (false, (84, 0, true, soa))) 22 ++
   List.repeat (Some (false, (84, 1, true, soa))) 2,
   Some stop,
   [Some (stop, [1; 1; 1])] ++ List.repeat (Some (216, 0, true, s, [1; 1; 1])) 10 ++
   [Some (stop, [0; 1; 1]); Some (stop, [1; 0; 1]); Some (stop, [0; 0; 0])]).
Set Printing Depth 10000.
Theorem commit_answers : map commit_samples linked_commits = [commit_expected; commit_expected].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions commit_answers.
