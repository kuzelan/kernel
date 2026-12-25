(* K0.3. The execution proof only needs the projections below. The
   witness supplies these jointly with the other profile requirements. *)
From Stdlib Require Import ZArith List.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K03 Require Import Effects Linked.
Import ListNotations Interface.
Local Open Scope Z_scope.

Definition base_pc := Z_to_bv 64 0x80000000.
Definition successor_pc := Z_to_bv 64 0x80000004.
Definition pending_word (pending : bool) := Z_to_bv 64 (if pending then 128 else 0).
Definition linked_word := Z_to_bv 32
  (bv_unsigned linked0 + 256 * bv_unsigned linked1 +
   65536 * bv_unsigned linked2 + 16777216 * bv_unsigned linked3).
Definition linked_rd := bv_extract 7 5 linked_word.

(* The optional host interface must not claim the four ordinary RAM bytes.
   Its backing register may otherwise contain any base, including None. *)
Definition ordinary_at_entry (host : option (bv 64)) : Prop :=
  match host with
  | None => True
  | Some b => bv_unsigned b + 8 <= 0x80000000 \/ 0x80000004 <= bv_unsigned b
  end.

Record Start (mem : ram) (s : regstate) (pending : bool) : Prop := {
  start_byte0 : mem 0x80000000 = linked0;
  start_byte1 : mem 0x80000001 = linked1;
  start_byte2 : mem 0x80000002 = linked2;
  start_byte3 : mem 0x80000003 = linked3;
  start_pc : register_lookup PC s = base_pc;
  start_priv : register_lookup cur_privilege s = Machine;
  start_hart : register_lookup hart_state s = HART_ACTIVE tt;
  start_elp : register_lookup elp s = Z_to_bv 1 0;
  start_status : register_lookup mstatus s = Z_to_bv 64 0x200000000;
  start_isa : register_lookup misa s = Z_to_bv 64 0x8000000000100100;
  start_mie : register_lookup mie s = Z_to_bv 64 0;
  start_mip : register_lookup mip s = pending_word pending;
  start_msip : register_lookup msip s = Z_to_bv 32 0;
  start_compare : register_lookup mtimecmp s = Z_to_bv 64 0;
  start_inhibit : register_lookup mcountinhibit s = Z_to_bv 32 0;
  start_filter : _get_CountSmcntrpmf_MINH (register_lookup minstretcfg s) = Z_to_bv 1 0;
  start_event : register_lookup written_event_index s = None;
  start_trigger : register_lookup written_trigger_index s = None;
  start_regions : register_lookup pma_regions s = k03_regions;
  start_cfg : forall i, 0 <= i < 16 -> vec_access_dec (register_lookup pmpcfg_n s) i = Z_to_bv 8 0;
  start_pmp : forall i, 0 <= i < 16 -> vec_access_dec (register_lookup pmpaddr_n s) i = Z_to_bv 64 0;
  start_ram : ordinary_at_entry (register_lookup htif_tohost_base s)
}.

Lemma loaded_word mem s p (H : Start mem s p) :
  Z_to_bv 32 (read_le32 mem 0x80000000) = linked_word.
Proof.
  unfold read_le32. rewrite (start_byte0 _ _ _ H).
  change (0x80000000 + 1) with 0x80000001.
  change (0x80000000 + 2) with 0x80000002.
  change (0x80000000 + 3) with 0x80000003.
  rewrite (start_byte1 _ _ _ H), (start_byte2 _ _ _ H), (start_byte3 _ _ _ H).
  reflexivity.
Qed.

Print Assumptions Start.
Print Assumptions loaded_word.
