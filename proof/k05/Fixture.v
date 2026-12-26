(* K0.5. Adapt K0.3 witness storage, alias and representation checks. Construct a full generated register state independently of execution. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Linked.
Import ListNotations Interface.
Local Open Scope Z_scope.

(* Raw storage includes every legal inactive trap save. A value being
   representable here does not imply it is accepted on a CSR write. *)
Record InitialWords := {
  old_x : Z -> bv 64;
  old_hpm : Z -> bv 64;
  old_scratch : bv 64;
  old_cause : bv 64;
  old_tval : bv 64;
  old_cycle : bv 64;
  old_instret : bv 64;
  old_time : bv 64;
  old_next : bv 64;
  old_increment : bool
}.

Definition base_pc := Z_to_bv 64 0x80000000.
Definition trap_pc := Z_to_bv 64 0x80000004.
Definition user_pc := Z_to_bv 64 0x80001000.
Definition successor_pc := Z_to_bv 64 0x80001004.
Definition pending_word (pending : bool) := Z_to_bv 64 (if pending then 128 else 0).
Definition initial_status (alt : bool) := Z_to_bv 64 (if alt then 0x200001800 else 0x200000000).
Definition after_status := Z_to_bv 64 0x200000080.
Definition destination (alt : bool) := if alt then Machine else User.

Definition loaded (other : ram) : ram := fun a =>
  if a =? 0x80000000 then linked0 else
  if a =? 0x80000001 then linked1 else
  if a =? 0x80000002 then linked2 else
  if a =? 0x80000003 then linked3 else
  if a =? 0x80000004 then linked4 else
  if a =? 0x80000005 then linked5 else
  if a =? 0x80000006 then linked6 else
  if a =? 0x80000007 then linked7 else
  if a =? 0x80001000 then linked8 else
  if a =? 0x80001001 then linked9 else
  if a =? 0x80001002 then linked10 else
  if a =? 0x80001003 then linked11 else
  if (0x80001004 <=? a) && (a <? 0x80002000) then Z_to_bv 8 0 else other a.

Definition slot_cfg i := Z_to_bv 8 (if i =? 0 then 0x1d else 0).
Definition slot_addr i := Z_to_bv 64 (if i =? 0 then 0x200005ff else 0).

Definition profile_word (alt : bool) (v : InitialWords) (pending : bool)
    (r : register_bitvector_64) : bv 64 :=
  match r with
  | PC => base_pc
  | misa => Z_to_bv 64 0x8000000000100100
  | mstatus => initial_status alt
  | mtvec => trap_pc
  | marchid => Z_to_bv 64 42
  | mip => pending_word pending
  | mscratch => old_scratch v
  | mepc => user_pc
  | mcause => old_cause v
  | mtval => old_tval v
  | mcycle => old_cycle v
  | minstret => old_instret v
  | mtime => old_time v
  | nextPC => old_next v
  | x1 => old_x v 1
  | x2 => old_x v 2
  | x3 => old_x v 3
  | x4 => old_x v 4
  | x5 => old_x v 5
  | x6 => old_x v 6
  | x7 => old_x v 7
  | x8 => old_x v 8
  | x9 => old_x v 9
  | x10 => old_x v 10
  | x11 => old_x v 11
  | x12 => old_x v 12
  | x13 => old_x v 13
  | x14 => old_x v 14
  | x15 => old_x v 15
  | x16 => old_x v 16
  | x17 => old_x v 17
  | x18 => old_x v 18
  | x19 => old_x v 19
  | x20 => old_x v 20
  | x21 => old_x v 21
  | x22 => old_x v 22
  | x23 => old_x v 23
  | x24 => old_x v 24
  | x25 => old_x v 25
  | x26 => old_x v 26
  | x27 => old_x v 27
  | x28 => old_x v 28
  | x29 => old_x v 29
  | x30 => old_x v 30
  | x31 => old_x v 31
  | _ => Z_to_bv 64 0
  end.

(* No reset or boot claim. Choose zeros for unused storage, no TLB
   entries, no host interface and a disabled trigger. *)
Definition profile_regs (alt : bool) (v : InitialWords) (pending : bool) : regstate :=
  {| HartState_s := fun _ => HART_ACTIVE tt;
     Privilege_s := fun _ => Machine;
     bitvector_1_s := fun _ => Z_to_bv 1 0;
     bitvector_128_s := fun _ => Z_to_bv 128 0;
     bitvector_192_s := fun _ => Z_to_bv 192 0;
     bitvector_3_s := fun _ => Z_to_bv 3 0;
     bitvector_32_s := fun _ => Z_to_bv 32 0;
     bitvector_320_s := fun _ => Z_to_bv 320 0;
     bitvector_4_s := fun _ => Z_to_bv 4 0;
     bitvector_5_s := fun _ => Z_to_bv 5 0;
     bitvector_64_s := profile_word alt v pending;
     bitvector_704_s := fun _ => Z_to_bv 704 0;
     bitvector_8_s := fun _ => Z_to_bv 8 0;
     bitvector_9_s := fun _ => Z_to_bv 9 0;
     bitvector_exp_8_s := fun _ => Z_to_bv 256 0;
     bool_s := fun r =>
       match r with minstret_increment => old_increment v | _ => false end;
     k03_pair_written_event_index_s := fun _ => None;
     k03_pair_written_trigger_index_s := fun _ => None;
     list_PMA_Region_s := fun _ => k03_regions;
     option_bitvector_64_s := fun _ => None;
     vector_1_Trigger_s := fun _ => vector_init 1 trig_reset_val;
     vector_1_bitvector_64_s := fun _ => vector_init 1 (Z_to_bv 64 0);
     vector_32_bitvector_64_s := fun r =>
       match r with
       | mhpmevent => vector_init 32 (Z_to_bv 64 0)
       | mhpmcounter => vec_init_fn 32 (old_hpm v)
       end;
     vector_64_bitvector_64_s := fun _ => vec_init_fn 64 slot_addr;
     vector_64_bitvector_8_s := fun _ => vec_init_fn 64 slot_cfg;
     vector_64_option_TLB_Entry_s := fun _ => vector_init 64 None |}.

Local Tactic Notation "index_cases" ident(i) integer(n) :=
  rewrite <- (Z2Nat.id i) by lia;
  generalize (Z.to_nat i) (Z2Nat.id i ltac:(lia));
  intros j Hj; do n (destruct j as [|j]; [solve [reflexivity | lia] |]); lia.

Definition witness_words : InitialWords :=
  {| old_x := Z_to_bv 64;
     old_hpm := fun _ => Z_to_bv 64 0;
     old_scratch := Z_to_bv 64 0;
     old_cause := Z_to_bv 64 0;
     old_tval := Z_to_bv 64 0;
     old_cycle := Z_to_bv 64 17;
     old_instret := Z_to_bv 64 0xffffffffffffffff;
     old_time := Z_to_bv 64 0;
     old_next := Z_to_bv 64 0;
     old_increment := false |}.

Definition witness_mem : ram := loaded (fun _ => Z_to_bv 8 0).
Definition witness_regs alt := profile_regs alt witness_words.

(* Read the generated CSR bodies directly, including the inaccessible
   user shadows. read_CSR also contains an unrelated seed case (0x015).
   Its get_16_random_bits external appears in ordinary assumption reports.
   No CSR index below selects that case. *)
Definition value64 (mem : ram) (s : regstate) (m : M (bv 64)) : option (bv 64) :=
  match run mem s m with Some (v, _, _) => Some v | None => None end.

Lemma full_word (w : bv 64) : bv_extract 0 64 w = w.
Proof. apply bv_eq. rewrite bv_extract_0_unsigned. apply bv_wrap_bv_unsigned. Qed.

Lemma time_shadow mem s (H : privLevel_is_virtual (register_lookup cur_privilege s) = false) :
  value64 mem s (read_CSR (Z_to_bv 12 0xc01)) = Some (register_lookup mtime s).
Proof.
  change (read_CSR (Z_to_bv 12 0xc01)) with
    (iMon_bind (get_mtime tt) (fun t =>
     iMon_bind (inVirtualPrivilege tt) (fun virt =>
     iMon_bind (if virt then
         iMon_bind (Defs.read_reg htimedelta) (fun d => returnM (subrange_vec_dec d 63 0))
       else returnM (zeros' 64))
       (fun d => returnM (add_vec (subrange_vec_dec t 63 0) d))))).
  change (get_mtime tt) with (@Defs.read_reg exception mtime).
  change (inVirtualPrivilege tt) with
    (iMon_bind (@Defs.read_reg exception cur_privilege) (fun p => returnM (privLevel_is_virtual p))).
  unfold value64. cbn [Defs.read_reg run iMon_bind answer returnM]. rewrite H.
  change (Some (bv_add (bv_extract 0 64 (register_lookup mtime s)) (Z_to_bv 64 0))
          = Some (register_lookup mtime s)).
  rewrite full_word. f_equal. apply bv_eq. rewrite bv_add_unsigned.
  change (bv_unsigned (Z_to_bv 64 0)) with 0.
  rewrite Z.add_0_r. apply bv_wrap_bv_unsigned.
Qed.

Lemma hpm_dispatch i (Hi : 3 <= i < 32) :
  read_CSR (Z_to_bv 12 (0xb00 + i)) = read_mhpmcounter i /\
  read_CSR (Z_to_bv 12 (0xc00 + i)) = read_mhpmcounter i /\
  read_CSR (Z_to_bv 12 (0x320 + i)) = read_mhpmevent i.
Proof. repeat split; index_cases i 32. Qed.

Definition CounterAliases (mem : ram) (s : regstate) : Prop :=
  let csr := fun n => value64 mem s (read_CSR (Z_to_bv 12 n)) in
  csr 0xb00 = Some (register_lookup mcycle s) /\
  csr 0xc00 = Some (register_lookup mcycle s) /\
  csr 0xc01 = Some (register_lookup mtime s) /\
  csr 0xb02 = Some (register_lookup minstret s) /\
  csr 0xc02 = Some (register_lookup minstret s) /\
  forall i, 3 <= i < 32 ->
    csr (0xb00 + i) = Some (vec_access_dec (register_lookup mhpmcounter s) i) /\
    csr (0xc00 + i) = Some (vec_access_dec (register_lookup mhpmcounter s) i) /\
    csr (0x320 + i) = Some (vec_access_dec (register_lookup mhpmevent s) i).

Theorem counter_aliases mem s (H : privLevel_is_virtual (register_lookup cur_privilege s) = false) :
  CounterAliases mem s.
Proof.
  unfold CounterAliases. cbv zeta beta.
  rewrite (time_shadow mem s H).
  do 5 (split; [first [reflexivity | match goal with |- _ = Some ?w =>
    exact (f_equal (@Some (bv 64)) (full_word w)) end] |]).
  intros i Hi. destruct (hpm_dispatch i Hi) as [Hm [Hu He]].
  rewrite Hm, Hu, He. repeat split.
  all: match goal with |- _ = Some ?w =>
    exact (f_equal (@Some (bv 64)) (full_word w)) end.
Qed.

(* Vector length predicates reflect configured dimensions even when
   the vector instruction extension itself is disabled. *)
Lemma profile_extensions e :
  hartSupports e = returnM
    (match e with
     | Ext_U | Ext_Zicsr | Ext_Zifencei | Ext_Svbare | Ext_Ziccif
     | Ext_Zvl32b | Ext_Zvl64b | Ext_Zvl128b | Ext_Zvl256b => true
     | _ => false
     end).
Proof. destruct e; reflexivity. Qed.

Lemma fixed_isa w :
  legalize_misa (Z_to_bv 64 0x8000000000100100) w =
    returnM (Z_to_bv 64 0x8000000000100100).
Proof. reflexivity. Qed.

(* The aliases agree even though Zicntr and Zihpm are disabled. The
   model has storage for machine HPM and selectors. A zero writable
   mask inhibits writes without forcing the stored counters to zero. *)
Lemma counter_access priv i (Hi : 0 <= i < 32) :
  is_CSR_accessible (Z_to_bv 12 (0xb00 + i)) Machine CSRRead = returnM (negb (i =? 1)) /\
  is_CSR_accessible (Z_to_bv 12 (0xb80 + i)) Machine CSRRead = returnM false /\
  is_CSR_accessible (Z_to_bv 12 (0xc00 + i)) priv CSRRead = returnM false /\
  is_CSR_accessible (Z_to_bv 12 (0xc80 + i)) priv CSRRead = returnM false.
Proof. repeat split; index_cases i 32. Qed.

Lemma inactive_hpm i (Hi : 3 <= i < 32) w :
  is_CSR_accessible (Z_to_bv 12 (0x320 + i)) Machine CSRRead = returnM true /\
  write_mhpmcounter i w = returnM tt /\ write_mhpmevent i w = returnM tt.
Proof. repeat split; index_cases i 32. Qed.

(* Legal inactive save representations in the configured Sail model.
   These are independent of whether such a trap can occur in this step. *)
Definition cause_words : list Z :=
  [0;1;2;3;4;5;6;7;8;9;11;12;13;15] ++
  map (Z.add 0x8000000000000000) [1;3;5;7;9;11].

Definition LegalSaves (v : InitialWords) : Prop :=
  In (old_cause v) (map (Z_to_bv 64) cause_words).

Lemma accepted_cause w old :
  In w (map (Z_to_bv 64) cause_words) ->
  legalize_cause old w false = returnM w.
Proof.
  cbn [cause_words app map In].
  repeat (intros [<- | H]; [reflexivity | revert H]).
  contradiction.
Qed.

(* Fixed configuration and passive device controls.
   The PLIC and absence of external interventions are platform premises.
   Sail models no separate PLIC, and the simple generator is off. *)
Record ProfileControls (s : regstate) : Prop := {
  config_ok : config_returns_true 3%nat (config_is_valid tt);
  profile_architecture : xlen = 64 /\ base_E_enabled = false /\ physaddr_bits = 56 /\
    priv_isa_version = Privileged_ISA_1_12 /\ get_config_rvfi tt = false;
  protection : sys_pmp_count = 16 /\ sys_pmp_usable_count = 16 /\ sys_pmp_grain = 0;
  counter_masks : plat_have_mcountinhibit = true /\
    plat_mcountinhibit_writable_bits = Z_to_bv 32 5 /\
    sys_mcounteren_writable_bits = Z_to_bv 32 0 /\
    sys_writable_hpm_counters = Z_to_bv 32 0 /\ plat_hpmcounter_width_bits = 64;
  identity_words : register_lookup mhartid s = Z_to_bv 64 0 /\
    register_lookup mvendorid s = Z_to_bv 32 0 /\
    register_lookup marchid s = Z_to_bv 64 42 /\
    register_lookup mimpid s = Z_to_bv 64 0 /\
    register_lookup mconfigptr s = Z_to_bv 64 0;
  control_words : register_lookup mtvec s = trap_pc /\
    register_lookup mcounteren s = Z_to_bv 32 0 /\
    register_lookup menvcfg s = Z_to_bv 64 0 /\
    register_lookup mseccfg s = Z_to_bv 64 0 /\
    register_lookup satp s = Z_to_bv 64 0 /\
    register_lookup medeleg s = Z_to_bv 64 0 /\
    register_lookup mideleg s = Z_to_bv 64 0 /\
    register_lookup hedeleg s = Z_to_bv 64 0 /\
    register_lookup hideleg s = Z_to_bv 64 0;
  devices : plat_have_clint = true /\ plat_clint_base = Z_to_bv 64 0x2000000 /\
    plat_clint_size = Z_to_bv 64 0xc000 /\ plat_have_sig = false /\
    register_lookup sig_meip s = Z_to_bv 1 0 /\
    register_lookup sig_msip s = Z_to_bv 1 0 /\
    register_lookup sig_seip s = Z_to_bv 1 0 /\
    register_lookup sig_ssip s = Z_to_bv 1 0 /\
    register_lookup sig_hgeip s = Z_to_bv 64 0
}.


(* Start fixes all inactive backing fields by construction. It imposes no
   constraint on generated transitions or external replies. *)
Definition Start alt other v pending mem s : Prop :=
  LegalSaves v /\ mem = loaded other /\ s = profile_regs alt v pending.

Theorem initial_profile alt other v pending (L : LegalSaves v) :
  let mem := loaded other in let s := profile_regs alt v pending in
  Start alt other v pending mem s /\ ProfileControls s /\
  CounterAliases mem s /\
  (forall i, 0 <= i < 32 ->
    value64 mem s (rX (Regno i)) = Some (if i =? 0 then Z_to_bv 64 0 else old_x v i)) /\
  (forall i, 3 <= i < 32 ->
    vec_access_dec (register_lookup mhpmcounter s) i = old_hpm v i /\
    vec_access_dec (register_lookup mhpmevent s) i = Z_to_bv 64 0) /\
  register_lookup PC s = base_pc /\ register_lookup cur_privilege s = Machine /\
  register_lookup hart_state s = HART_ACTIVE tt /\
  register_lookup misa s = Z_to_bv 64 0x8000000000100100 /\
  register_lookup mstatus s = initial_status alt /\
  register_lookup mepc s = user_pc /\ register_lookup mie s = Z_to_bv 64 0 /\
  register_lookup mip s = pending_word pending /\
  register_lookup mtimecmp s = Z_to_bv 64 0 /\ register_lookup msip s = Z_to_bv 32 0 /\
  register_lookup mcountinhibit s = Z_to_bv 32 0 /\
  register_lookup minstretcfg s = Z_to_bv 64 0 /\
  register_lookup elp s = Z_to_bv 1 0 /\
  register_lookup written_event_index s = None /\
  register_lookup written_trigger_index s = None /\
  register_lookup htif_tohost_base s = None /\ register_lookup pma_regions s = k03_regions /\
  register_lookup mcycle s = old_cycle v /\ register_lookup minstret s = old_instret v /\
  register_lookup mtime s = old_time v /\ register_lookup mscratch s = old_scratch v /\
  register_lookup mcause s = old_cause v /\ register_lookup mtval s = old_tval v /\
  register_lookup nextPC s = old_next v /\ register_lookup minstret_increment s = old_increment v.
Proof.
  intros mem s.
  split; [exact (conj L (conj eq_refl eq_refl)) |].
  split; [constructor; [exact k03_config_valid | ..]; repeat split |].
  split; [apply counter_aliases; reflexivity |].
  split.
  - intros i Hi.
    assert (Hz : zero_reg = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    rewrite <- Hz. index_cases i 32.
  - split; [intros i Hi; split; index_cases i 32 | repeat split].
Qed.

Theorem loaded_exact other :
  let mem := loaded other in
  read_le32 mem 0x80000000 = 0x30200073 /\
  read_le32 mem 0x80000004 = 0x00000013 /\
  read_le32 mem 0x80001000 = 0x02a00293 /\
  (forall a, 0x80001004 <= a < 0x80002000 -> mem a = Z_to_bv 8 0) /\
  (forall a, a < 0x80000000 \/ 0x80000008 <= a < 0x80001000 \/ 0x80002000 <= a ->
    mem a = other a) /\
  bv_unsigned base_pc mod 4 = 0 /\ bv_unsigned trap_pc = bv_unsigned base_pc + 4 /\
  bv_unsigned user_pc = bv_unsigned base_pc + 4096 /\ bv_unsigned user_pc mod 4096 = 0 /\
  bv_unsigned successor_pc = bv_unsigned user_pc + 4 /\
  0x80000000 <= bv_unsigned base_pc /\ bv_unsigned user_pc + 4096 <= 0x87e00000 /\
  0x87e00000 < 2^56.
Proof.
  intros mem. do 3 (split; [reflexivity |]).
  split; [|split; [| repeat split; vm_compute; discriminate]].
  all: intros a Ha; unfold mem, loaded;
    repeat (destruct (a =? _) eqn:E; [apply Z.eqb_eq in E; lia | clear E]).
  - rewrite (proj2 (Z.leb_le _ _) (proj1 Ha)), (proj2 (Z.ltb_lt _ _) (proj2 Ha)). reflexivity.
  - destruct ((0x80001004 <=? a) && (a <? 0x80002000)) eqn:E; [|reflexivity].
    apply Bool.andb_true_iff in E as [H G]. apply Z.leb_le in H. apply Z.ltb_lt in G. lia.
Qed.

Theorem protection_exact alt v p :
  let s := profile_regs alt v p in
  let cfg := fun i => vec_access_dec (register_lookup pmpcfg_n s) i in
  let addr := fun i => vec_access_dec (register_lookup pmpaddr_n s) i in
  forall i, 0 <= i < 16 ->
    cfg i = slot_cfg i /\ addr i = slot_addr i /\
    pmpLocked (cfg i) = false /\ pmpTORLocked (cfg (i+1)) = false /\
    pmpWriteCfg (cfg i) (slot_cfg i) = Ret (slot_cfg i) /\
    pmpWriteAddr (pmpLocked (cfg i)) (pmpTORLocked (cfg (i+1)))
      (addr i) (slot_addr i) = slot_addr i /\
    pmpMatchAddr (Physaddr base_pc) (Z_to_bv 64 4) (cfg i) (addr i) (if i =? 0 then Z_to_bv 64 0 else addr (i-1)) =
      Ret PMP_NoMatch.
Proof. intros s cfg addr i Hi.
  rewrite <- (Z2Nat.id i) by lia;
  generalize (Z.to_nat i) (Z2Nat.id i ltac:(lia));
  intros j Hj; do 16 (destruct j as [|j]; [repeat split; vm_compute; f_equal; apply bv_eq; reflexivity |]); lia.
Qed.

Theorem napot :
  let cfg := slot_cfg 0 in let a := slot_addr 0 in
  pmpAddrMatchType_encdec_backwards (_get_Pmpcfg_ent_A cfg) = NAPOT /\
  _get_Pmpcfg_ent_R cfg = Z_to_bv 1 1 /\ _get_Pmpcfg_ent_W cfg = Z_to_bv 1 0 /\
  pmpCheckRWX cfg (InstructionFetch tt) = Ret true /\
  pmpMatchAddr (Physaddr user_pc) (Z_to_bv 64 4) cfg a (Z_to_bv 64 0) = Ret PMP_Match /\
  forall pa width prev, pmpMatchAddr (Physaddr pa) width cfg a prev =
    Ret (pmpRangeMatch 0x80001000 0x80002000 (@uint 64 pa) (@uint 64 width)).
Proof. repeat split; apply bv_eq; reflexivity. Qed.

Theorem legal_start alt other v p (L : LegalSaves v) :
  let s := profile_regs alt v p in let mem := loaded other in
  legalize_xepc (register_lookup mepc s) = Ret user_pc /\
  align_pc (register_lookup mepc s) = Ret user_pc /\
  legalize_tvec (Z_to_bv 64 0) (register_lookup mtvec s) plat_mtvec_direct_mode_supported
    plat_mtvec_direct_base_alignment_exp plat_mtvec_vectored_mode_supported
    plat_mtvec_vectored_base_alignment_exp = Ret trap_pc /\
  trapVectorMode_forwards (_get_Mtvec_Mode (register_lookup mtvec s)) = TV_Direct /\
  value64 mem s (legalize_mstatus (initial_status (negb alt)) (register_lookup mstatus s))
    = Some (initial_status alt) /\
  (forall prior, legalize_cause prior (register_lookup mcause s) false = Ret (old_cause v)).
Proof.
  intros s mem. repeat split; try (intro prior; apply accepted_cause; exact L).
  all: destruct alt; vm_compute; f_equal; apply bv_eq; reflexivity.
Qed.

Theorem witness_start alt pending :
  Start alt (fun _ => Z_to_bv 8 0) witness_words pending witness_mem (witness_regs alt pending).
Proof. split; [left; reflexivity | split; reflexivity]. Qed.

Print Assumptions full_word.
Print Assumptions time_shadow.
Print Assumptions hpm_dispatch.
Print Assumptions counter_aliases.
Print Assumptions profile_extensions.
Print Assumptions fixed_isa.
Print Assumptions counter_access.
Print Assumptions inactive_hpm.
Print Assumptions accepted_cause.
Print Assumptions initial_profile.
Print Assumptions loaded_exact.
Print Assumptions protection_exact.
Print Assumptions napot.
Print Assumptions legal_start.
Print Assumptions witness_start.
