(* K1.10. The ten runs at both linked bases. *)
From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K05 Require Import Effects.
From K06 Require Import Replies.
From K09 Require Import Loads.
From K11 Require Import Shared.
From K1 Require Import Readback Priority Windows Placed SwitchFiles.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition linked_switches := [(switch_linked_entry, switch_linked_bytes); (switch_high_entry, switch_high_bytes)].

(* One digit per part. A wrong fault or any other unexpected answer gives 9. *)
Definition switch_view (s : regstate) :=
  List.fold_left (fun z a => 10 * z +
    match pmp_answer s a 8 ReadOp User, pmp_answer s a 8 WriteOp User, pmp_answer s a 4 ExecuteOp User with
    | Some r, Some w, Some x => (if r then 1 else 0) + (if w then 2 else 0) + (if x then 4 else 0)
    | _, _, _ => 9 end)
    [0x80010000; 0x80011000; 0x80012000; 0x80013000; 0x80014000; 0x80015000; 0x80016000; 0x80016020] 0.

(* Keep the view at entry and each change after a call. *)
Fixpoint switch_run (mem : ram) (b index : Z) (s : regstate) (r : Role) (count : nat) (trail : list Z) :=
  match count with
  | O => Some (bv_unsigned (register_lookup PC s) - b,
      readback_matches (window_settings adjacent_layout r) (register_lookup pmpcfg_n s) (register_lookup pmpaddr_n s),
      rev trail)
  | S rest => match serve_run mem s (try_step index false), trail with
    | Some (_, t, _), last :: _ => let now := switch_view t in
        switch_run mem b (index + 1) t r rest (if now =? last then trail else now :: trail)
    | _, _ => None end
  end.

Definition switch_entries (k : Z) r :=
  map (fun '(i, (c, v)) => (k + Z.of_nat i, c, v)) (List.combine (seq 0 8) (role_entries adjacent_layout r)).
Definition switch_config r := fold_right (fun '(c, _) w => c + 256 * w) 0 (role_entries adjacent_layout r).
(* run_start sets a0 and a1. Only run 8 adds a bit to a5. *)
Definition switch_start b l word extra enabled :=
  let values := map snd (role_entries adjacent_layout RoleA) in
  let value i := Z_to_bv 64 (nth i values 0) in
  updated [put_reg x5 (Z_to_bv 64 word); put_reg x12 (value 2%nat); put_reg x13 (value 3%nat);
    put_reg x14 (value 4%nat); put_reg x15 (Z_to_bv 64 (nth 5 values 0 + extra));
    put_reg x16 (value 6%nat); put_reg x17 (value 7%nat)]
    (run_start b l (nth 1 values 0) (nth 0 values 0) enabled).
Definition switch_first b := switch_start b (switch_entries 0 RoleS) (switch_config RoleA) 0 0x80.
Definition switch_cases b :=
  let a := switch_entries 0 RoleA in
  let s := switch_entries 0 RoleS in
  let request l r := (switch_start b l (switch_config r) 0 0, r) in
  [(switch_first b, RoleA); request a RoleA; request [] RoleS;
   request (map (fun '(i, c, v) => if i =? 3 then (3, 0, 0x200045ff) else (i, c, v)) a) RoleB;
   request (switch_entries 8 RoleS) RoleA; request ((12, 0x80, 0) :: s) RoleA;
   request ((3, 0x9b, 0x200045ff) :: firstn 3 s) RoleB;
   (switch_start b s (switch_config RoleA) (2 ^ 54) 0, RoleA);
   (switch_start b s 0x1a1d 0 0, RoleA); (switch_start b s (switch_config RoleA + 0x19 * 2 ^ 48) 0 0, RoleA)].

Definition switch_samples '(b, bytes) :=
  map (fun '(s, r) => switch_run (file_alone b bytes) b 0 s r 32 [switch_view s]) (switch_cases b).
Definition switch_expected := [
  Some (256, true, [5311; 0; 53000000]); Some (256, true, [53000000; 0; 53000000]);
  Some (256, true, [0; 5311]); Some (256, true, [53000000; 0; 530000]);
  Some (256, true, [5311; 0; 53000000]); Some (128, false, [5311; 0; 53000000]);
  Some (128, false, [3000000; 3500000]); Some (128, true, [5311; 0; 53000000]);
  Some (128, false, [5311; 0; 50000000]); Some (256, false, [5311; 0; 53000010])].
Theorem switch_answers : map switch_samples linked_switches = [switch_expected; switch_expected].
Proof. vm_compute. reflexivity. Qed.

Print Assumptions switch_answers.
