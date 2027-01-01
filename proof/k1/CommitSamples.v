(* K1.11 and K1.12. Run the linked bytes, keeping the state for the next call. *)
From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K05 Require Import Effects.
From K06 Require Import Replies.
From K09 Require Import Loads.
From K1 Require Import Placed SwitchRuns MachineException CommitFiles.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition linked_commits := [(commit_linked_entry, commit_linked_bytes); (commit_high_entry, commit_high_bytes)].

(* The old handler is just mret. *)
Definition sample_vector := 0x80200000.
Definition sample_memory b bytes : ram := fun a =>
  if (sample_vector <=? a) && (a <? sample_vector + 4)
  then file_alone sample_vector [0x73; 0; 0x20; 0x30] a else file_alone b bytes a.
Definition sample_start b l m x :=
  updated [put_reg mtvec (Z_to_bv 64 sample_vector); put_reg mscratch (Z_to_bv 64 m)] (switch_start b l x 0 0x80).

(* Check every state, even when the eight probes give the same answers as last time. *)
Definition sample_safe s := match register_lookup cur_privilege s with Machine => true | _ => false end &&
  (bv_unsigned (_get_Mstatus_MIE (register_lookup mstatus s)) =? 0).
Definition sample_pc s := bv_unsigned (register_lookup PC s).
Definition commit_sample := (regstate * list Z * bool)%type.
Definition sample_first s : commit_sample := (s, [switch_view s], sample_safe s).
Definition sample_next (x : commit_sample) t : commit_sample :=
  let '(_, views, ok) := x in
  let v := switch_view t in (t, if v =? hd (-1) views then views else v :: views, ok && sample_safe t).
Definition sample_answer b (x : commit_sample) :=
  let '(s, views, ok) := x in
  (sample_pc s - b, bv_unsigned (register_lookup mscratch s), ok, rev views).
Definition sample_step mem i (x : commit_sample) :=
  match serve_run mem (fst (fst x)) (try_step i false) with
  | Some (false, t, es) => Some (sample_next x t, Z.of_nat (length (buses es)))
  | _ => None end.
Fixpoint sample_calls mem i (x : commit_sample) n :=
  match n with
  | O => Some x
  | S k => match sample_step mem i x with Some (y, _) => sample_calls mem (i + 1) y k | _ => None end
  end.

Definition sample_exception : ExceptionContext := {| ExceptionContext_trap := E_Hardware_Error tt;
  ExceptionContext_excinfo_is_gva := false; ExceptionContext_excinfo := Z_to_bv 64 0x1234;
  ExceptionContext_excinfo2 := None; ExceptionContext_excinst := None; ExceptionContext_excinst_offset := Z_to_bv 5 0;
  ExceptionContext_ext := None |}.

(* Count the handler call at index i. Resume only if mret restored the interrupted PC. *)
Definition sample_inject b mem i (x : commit_sample) remaining :=
  let s := fst (fst x) in
  match commit_inject mem s sample_exception with
  | Some t =>
    match sample_step mem i (sample_next x t) with
    | Some (y, 1) =>
      if sample_pc t =? sample_vector then
        if sample_pc (fst (fst y)) =? sample_pc s
        then option_map (pair true) (sample_calls mem (i + 1) y remaining) else None
      else if sample_pc t =? b + 84 then Some (false, y) else None
    | _ => None end
  | _ => None end.
