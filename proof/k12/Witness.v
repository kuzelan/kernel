(* K0.12. Closed pairs of machines, at the first and the last allowed base, and
   the generated step evaluated on them. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
From K09 Require Import Loads Access Program Window.
From K12 Require Import Supply Guard Registers OneLoad Pair.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The load stands at the start of the window. Every other byte of the window
   has its top bit set. Outside it no two bytes of the two machines agree. *)
Definition ram_of b word (upper : bool) : ram := fun a =>
  let o := a - (b + 4096) in
  if (0 <=? o) && (o <? 4) then Z_to_bv 8 (word / 2^(8 * o)) else
  if (0 <=? o) && (o <? 4096) then Z_to_bv 8 (128 + (7 * o + o / 256) mod 128)
    else Z_to_bv 8 (if upper then a + 1 else a).
Lemma rams_related b word : same_window b (ram_of b word false) (ram_of b word true) /\
  forall a, ~ b + 4096 <= a < b + 8192 -> ram_of b word true a <> ram_of b word false a.
Proof.
  split; intros a A; unfold ram_of; cbv zeta.
  - destruct (_ && _); [reflexivity |]. replace ((0 <=? a - (b + 4096)) && (a - (b + 4096) <? 4096)) with true
      by lia. reflexivity.
  - replace ((0 <=? a - (b + 4096)) && (a - (b + 4096) <? 4)) with false by lia.
    replace ((0 <=? a - (b + 4096)) && (a - (b + 4096) <? 4096)) with false by lia.
    intro E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap in E.
    change (bv_modulus 8) with 256 in E.
    Z.to_euclidean_division_equations; lia.
Qed.
(* Register 5 holds x. The others hold their number, and the rest of the state
   differs between the machines where User cannot see it. *)
Definition words_of x (upper : bool) : InitialWords :=
  {| old_x := fun k => Z_to_bv 64 (if k =? 5 then x else k);
     old_hpm := fun _ => Z_to_bv 64 0;
     old_scratch := Z_to_bv 64 (if upper then 0x5678 else 0x1234);
     old_cause := Z_to_bv 64 (if upper then 2 else 0x8000000000000007);
     old_tval := Z_to_bv 64 (if upper then 3 else 1);
     old_cycle := Z_to_bv 64 (if upper then 40 else 17);
     old_instret := Z_to_bv 64 (if upper then 100 else 0xffffffffffffffff);
     old_time := Z_to_bv 64 (if upper then 9 else 4);
     old_next := Z_to_bv 64 0;
     old_increment := false |}.
Definition machine b (mpie : bool) x (upper : bool) : regstate := updated [
  put_reg cur_privilege User; put_reg PC (Z_to_bv 64 (b + 4096)); put_reg mstatus (status mpie false false false);
  put_reg mtvec (Z_to_bv 64 (if upper then other_vector (b + 36) else b + 36));
  put_reg mepc (Z_to_bv 64 (if upper then b + 8 else b + 4)); put_reg mtimecmp (Z_to_bv 64 4)]
    (start b (words_of x upper) upper).
Theorem machines_related b mpie x word : Related b (b + 36) (b + 4096) mpie (ram_of b word false) (ram_of b word true)
  (machine b mpie x false) (machine b mpie x true).
Proof.
  constructor.
  - exists false. constructor; [constructor; [constructor |..] | split |..]; reflexivity.
  - exists true. constructor; [constructor; [constructor |..] | split |..]; reflexivity.
  - intros k K. apply in_map_iff in K as (i & <- & K). apply in_seq in K.
    do 32 (destruct i as [|i]; [reflexivity || lia |]). lia.
  - apply rams_related.
Qed.
Theorem machines_differ b mpie x word : let s := machine b mpie x false in let q := machine b mpie x true in
  (forall a, ~ b + 4096 <= a < b + 8192 -> ram_of b word true a <> ram_of b word false a) /\
  Forall (fun r => register_lookup (R_bitvector_64 r) q <> register_lookup (R_bitvector_64 r) s)
    [mscratch; mcause; mtval; mtime; minstret; mip] /\
  (0 <= b < 2^64 - 8 -> register_lookup mepc q <> register_lookup mepc s).
Proof.
  split; [apply rams_related |]. split.
  - repeat constructor; intro E; apply (f_equal bv_unsigned) in E; vm_compute in E; discriminate E.
  - intros B E. apply (f_equal bv_unsigned) in E. change (bv_unsigned (Z_to_bv 64 (b + 8))
      = bv_unsigned (Z_to_bv 64 (b + 4))) in E.
    rewrite !word_value in E by (unfold Word; lia). lia.
Qed.

(* One row: funct3, rd, rs1, whether x5 is relative to the window, x5, offset. *)
Definition load_cases : list (Z * Z * Z * bool * Z * Z) :=
  map (fun f => (f, 10, 5, true, 256, 0)) [0; 1; 2; 3; 4; 5; 6] ++
  map (fun o => (3, 10, 5, true, 256, o)) [1; 2; 3; 4; 5; 6; 7] ++
  map (fun o => (3, 10, 5, true, 4096, o)) [-8; -7; -6; -5; -4; -3; -2; -1; 0] ++
  map (fun o => (2, 10, 5, true, 4096, o)) [-4; -3; -2; -1] ++
  map (fun o => (1, 10, 5, true, 4096, o)) [-2; -1] ++
  [(3, 10, 5, true, 0, -4); (3, 10, 5, true, 0, -1); (1, 10, 5, true, 0, -1);
   (2, 0, 5, true, 256, 0); (2, 10, 0, true, 256, 0); (2, 5, 5, true, 256, 0);
   (3, 10, 5, false, 2^64 - 8, 16); (3, 10, 5, false, 0, 0); (3, 10, 5, false, 0x200bff8, 0)].
Definition data_reads (es : list k05_event) : list Z := List.flat_map (fun e => match e with
  | IEvent (MemRead q) (inl (v, _)) => match q.(MemReq.access_kind) with
    | AK_Read (Read_plain, Load Data) => [bv_unsigned q.(MemReq.address); Z.of_N q.(MemReq.size);
      bv_unsigned v] | _ => [] end
  | _ => [] end) es.
Definition case_row b mpie upper (c : Z * Z * Z * bool * Z * Z) : list Z :=
  let '(funct, rd, rs1, relative, x, o) := c in
  let word := (o mod 4096) * 2^20 + rs1 * 2^15 + funct * 2^12 + rd * 2^7 + 3 in
  let mem := ram_of b word upper in let s := machine b mpie (if relative then b + 4096 + x else x) upper in
  match supply_run mem s (try_step 0 false), supply_run mem (opened s) (run_hart_active 0) with
  | Some (false, v, es), Some (Step_Execute (result, _), _, _) =>
    let read := fun q => bv_unsigned (register_lookup (R_bitvector_64 q) v) in
    [b; flag upper; word; kind_of result; read PC; level (register_lookup cur_privilege v); read mstatus;
      bv_unsigned (held v rd);
     read mcause; read mepc; read mtval; Z.of_nat (List.length (writes es)); Z.of_nat (List.length es)] ++ data_reads es
  | _, _ => [] end.
Definition case_rows := List.flat_map (fun '(b, mpie) => List.flat_map (fun upper => map (case_row b mpie upper)
  load_cases) [false; true])
  [(0x80000000, true); (0x87dfe000, false)].
Set Printing Depth 10000.
Eval vm_compute in case_rows.

Check machines_related.
Check machines_differ.

Print Assumptions rams_related.
Print Assumptions machines_related.
Print Assumptions machines_differ.
