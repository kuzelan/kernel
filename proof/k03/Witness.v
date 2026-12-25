(* K0.3. Construct a full generated register state independently of execution. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K03 Require Import Effects Linked Start.
Import ListNotations Interface.
Local Open Scope Z_scope.

(* Raw storage includes every legal inactive trap save. A value being
   representable here does not imply it is accepted on a CSR write. *)
Record InitialWords := {
  old_x : Z -> bv 64;
  old_hpm : Z -> bv 64;
  old_scratch : bv 64;
  old_epc : bv 64;
  old_cause : bv 64;
  old_tval : bv 64;
  old_cycle : bv 64;
  old_instret : bv 64;
  old_time : bv 64;
  old_next : bv 64;
  old_increment : bool
}.

Definition load_four (other : ram) : ram := fun a =>
  if a =? 0x80000000 then linked0 else
  if a =? 0x80000001 then linked1 else
  if a =? 0x80000002 then linked2 else
  if a =? 0x80000003 then linked3 else other a.

Definition profile_word (v : InitialWords) (pending : bool)
    (r : register_bitvector_64) : bv 64 :=
  match r with
  | PC => base_pc
  | misa => Z_to_bv 64 0x8000000000100100
  | mstatus => Z_to_bv 64 0x200000000
  | marchid => Z_to_bv 64 42
  | mip => pending_word pending
  | mscratch => old_scratch v
  | mepc => old_epc v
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
Definition profile_regs (v : InitialWords) (pending : bool) : regstate :=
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
     bitvector_64_s := profile_word v pending;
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
     vector_64_bitvector_64_s := fun _ => vector_init 64 (Z_to_bv 64 0);
     vector_64_bitvector_8_s := fun _ => vector_init 64 (Z_to_bv 8 0);
     vector_64_option_TLB_Entry_s := fun _ => vector_init 64 None |}.

Local Tactic Notation "index_cases" ident(i) integer(n) :=
  rewrite <- (Z2Nat.id i) by lia;
  generalize (Z.to_nat i) (Z2Nat.id i ltac:(lia));
  intros j Hj; do n (destruct j as [|j]; [solve [reflexivity | lia] |]); lia.

Lemma profile_start other v pending :
  Start (load_four other) (profile_regs v pending) pending.
Proof.
  constructor; try reflexivity; try exact I.
  all: intros i Hi; index_cases i 16.
Qed.

Definition witness_words : InitialWords :=
  {| old_x := Z_to_bv 64;
     old_hpm := fun _ => Z_to_bv 64 0;
     old_scratch := Z_to_bv 64 0;
     old_epc := Z_to_bv 64 0;
     old_cause := Z_to_bv 64 0;
     old_tval := Z_to_bv 64 0;
     old_cycle := Z_to_bv 64 17;
     old_instret := Z_to_bv 64 0xffffffffffffffff;
     old_time := Z_to_bv 64 0;
     old_next := Z_to_bv 64 0;
     old_increment := false |}.

Definition witness_mem : ram := load_four (fun _ => Z_to_bv 8 0).
Definition witness_regs : bool -> regstate := profile_regs witness_words.

Theorem witness_start pending : Start witness_mem (witness_regs pending) pending.
Proof. apply profile_start. Qed.

(* Read the generated CSR bodies directly, including the inaccessible
   user shadows. read_CSR also contains an unrelated seed case (0x015).
   Its get_16_random_bits external appears in ordinary assumption reports.
   No CSR index below selects that case. *)
Definition value64 (mem : ram) (s : regstate) (m : M (bv 64)) : option (bv 64) :=
  match run mem s m with Some (v, _, _) => Some v | None => None end.

Lemma full_word (w : bv 64) : bv_extract 0 64 w = w.
Proof. apply bv_eq. rewrite bv_extract_0_unsigned. apply bv_wrap_bv_unsigned. Qed.

Lemma time_shadow mem s (H : register_lookup cur_privilege s = Machine) :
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

Theorem counter_aliases mem s (H : register_lookup cur_privilege s = Machine) :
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
  bv_unsigned (old_epc v) mod 4 = 0 /\
  In (old_cause v) (map (Z_to_bv 64) cause_words).

Lemma accepted_cause w old :
  In w (map (Z_to_bv 64) cause_words) ->
  legalize_cause old w false = returnM w.
Proof.
  cbn [cause_words app map In].
  repeat (intros [<- | H]; [reflexivity | revert H]).
  contradiction.
Qed.

Lemma accepted_epc (w : bv 64) (H : bv_unsigned w mod 4 = 0) :
  legalize_xepc w = returnM w /\ align_pc w = returnM w.
Proof.
  assert (E : bv_concat 64 (bv_extract 2 62 w)
    (bv_concat 2 (Z_to_bv 2 0) (bv_extract 0 0 w)) = w).
  { apply bv_eq.
    rewrite !bv_concat_unsigned by reflexivity.
    rewrite !bv_extract_unsigned, Z.shiftr_div_pow2 by (cbv; discriminate).
    change (bv_unsigned (Z_to_bv 2 0)) with 0.
    unfold bv_wrap.
    change (bv_modulus 0) with 1.
    rewrite Z.mod_1_r, Z.shiftl_0_l, !Z.lor_0_r.
    rewrite Z.shiftl_mul_pow2 by (cbv; discriminate).
    pose proof (bv_unsigned_in_range 64 w) as Hw.
    change (bv_modulus 64) with 18446744073709551616 in Hw.
    change (bv_modulus 62) with 4611686018427387904.
    change (2 ^ Z.of_N 2) with 4. lia. }
  split; exact (f_equal (@returnM (bv 64)) E).
Qed.

(* Additional fixed profile conditions beyond the Start projections.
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
  control_words : register_lookup mtvec s = Z_to_bv 64 0 /\
    register_lookup mcounteren s = Z_to_bv 32 0 /\
    register_lookup menvcfg s = Z_to_bv 64 0 /\
    register_lookup mseccfg s = Z_to_bv 64 0 /\
    register_lookup satp s = Z_to_bv 64 0 /\
    register_lookup medeleg s = Z_to_bv 64 0 /\
    register_lookup mideleg s = Z_to_bv 64 0;
  devices : plat_have_clint = true /\ plat_clint_base = Z_to_bv 64 0x2000000 /\
    plat_clint_size = Z_to_bv 64 0xc000 /\ plat_have_sig = false /\
    register_lookup sig_meip s = Z_to_bv 1 0 /\
    register_lookup sig_msip s = Z_to_bv 1 0 /\
    register_lookup sig_seip s = Z_to_bv 1 0 /\
    register_lookup sig_ssip s = Z_to_bv 1 0 /\
    register_lookup sig_hgeip s = Z_to_bv 64 0
}.

Record InitialProfile (other : ram) (v : InitialWords) (pending : bool)
    (mem : ram) (s : regstate) : Prop := {
  entry_inputs : Start mem s pending;
  entry_controls : ProfileControls s;
  entry_ram : forall a, a < 0x80000000 \/ 0x80000004 <= a -> mem a = other a;
  entry_bus : answer mem s (MemRead fetch_request) =
    Some (inl (linked_word, Z_to_bv 0 0), s);
  entry_gpr : forall i, 0 <= i < 32 ->
    value64 mem s (rX (Regno i)) = Some (if i =? 0 then Z_to_bv 64 0 else old_x v i);
  entry_hpm : forall i, 3 <= i < 32 ->
    vec_access_dec (register_lookup mhpmcounter s) i = old_hpm v i /\
    vec_access_dec (register_lookup mhpmevent s) i = Z_to_bv 64 0;
  entry_cycle : register_lookup mcycle s = old_cycle v;
  entry_instret : register_lookup minstret s = old_instret v;
  entry_time : register_lookup mtime s = old_time v;
  entry_scratch : register_lookup mscratch s = old_scratch v;
  entry_epc : register_lookup mepc s = old_epc v;
  entry_cause : register_lookup mcause s = old_cause v;
  entry_tval : register_lookup mtval s = old_tval v;
  entry_next : register_lookup nextPC s = old_next v;
  entry_increment : register_lookup minstret_increment s = old_increment v
}.

(* Stronger than existence over legal saves. No restriction at all on
   these raw words is necessary to construct the complete state. *)
Theorem initial_profile other v pending :
  InitialProfile other v pending (load_four other) (profile_regs v pending).
Proof.
  constructor; try reflexivity.
  - apply profile_start.
  - constructor; [exact k03_config_valid | ..]; repeat split.
  - intros a Ha. unfold load_four.
    repeat (destruct (a =? _) eqn:E; [apply Z.eqb_eq in E; lia | clear E]).
    reflexivity.
  - intros i Hi.
    assert (Hz : zero_reg = Z_to_bv 64 0) by (apply bv_eq; reflexivity).
    rewrite <- Hz. index_cases i 32.
  - intros i Hi. split; index_cases i 32.
Qed.

(* Probe the individual CSR bodies as representation checks only. These
   reads and writes are not instructions in the execution trace. *)
Definition SaveAccepted (mem : ram) (s : regstate) (csr : Z)
    (r : register_bitvector_64) (w : bv 64) : Prop :=
  value64 mem s (read_CSR (Z_to_bv 12 csr)) = Some w /\
  forall prior, exists es,
    run mem prior (write_CSR (Z_to_bv 12 csr) w) =
      Some (Ok w, register_set r w prior, es).

Definition SavesRepresented (mem : ram) (s : regstate) (v : InitialWords) : Prop :=
  SaveAccepted mem s 0x340 mscratch (old_scratch v) /\
  SaveAccepted mem s 0x341 mepc (old_epc v) /\
  SaveAccepted mem s 0x342 mcause (old_cause v) /\
  SaveAccepted mem s 0x343 mtval (old_tval v).

Theorem legal_start other v pending (L : LegalSaves v) :
  let mem := load_four other in
  let s := profile_regs v pending in
  InitialProfile other v pending mem s /\
  CounterAliases mem s /\ SavesRepresented mem s v.
Proof.
  intros mem s. split; [apply initial_profile |].
  split; [apply counter_aliases; reflexivity |].
  destruct L as [He Hc]. destruct (accepted_epc _ He) as [Hw Hr].
  unfold SavesRepresented, SaveAccepted.
  repeat split; try reflexivity.
  - intros []. eexists. reflexivity.
  - change (read_CSR (Z_to_bv 12 0x341)) with
      (iMon_bind (@Defs.read_reg exception mepc) align_pc).
    unfold value64. rewrite run_bind, run_read.
    change (register_lookup mepc s) with (old_epc v).
    rewrite Hr. reflexivity.
  - intros [].
    change (write_CSR (Z_to_bv 12 0x341) (old_epc v)) with
      (iMon_bind (set_xepc Machine (old_epc v)) (fun t => returnM (Ok t : result (bv 64) unit))).
    unfold set_xepc. rewrite Hw. eexists. reflexivity.
  - intros [].
    change (write_CSR (Z_to_bv 12 0x342) (old_cause v)) with
      (iMon_bind (Defs.read_reg mcause) (fun old =>
       iMon_bind (legalize_cause old (old_cause v) false) (fun w =>
       iMon_bind (Defs.write_reg mcause w) (fun _ =>
       iMon_bind (Defs.read_reg mcause) (fun t => returnM (Ok t : result (bv 64) unit)))))).
    cbn [run iMon_bind answer Defs.read_reg].
    rewrite (accepted_cause _ _ Hc). eexists. reflexivity.
  - intros []. eexists. reflexivity.
Qed.

Theorem witness_profile pending :
  InitialProfile (fun _ => Z_to_bv 8 0) witness_words pending
    witness_mem (witness_regs pending) /\
  CounterAliases witness_mem (witness_regs pending) /\
  SavesRepresented witness_mem (witness_regs pending) witness_words.
Proof. apply legal_start. split; [reflexivity | left; reflexivity]. Qed.

Theorem witness_inputs pending :
  let s := witness_regs pending in
  (forall i, 0 <= i < 32 ->
    value64 witness_mem s (rX (Regno i)) = Some (Z_to_bv 64 i)) /\
  register_lookup mcycle s = Z_to_bv 64 17 /\
  register_lookup minstret s = Z_to_bv 64 0xffffffffffffffff /\
  register_lookup mtime s = Z_to_bv 64 0 /\
  register_lookup mip s = Z_to_bv 64 (if pending then 128 else 0) /\
  register_lookup mscratch s = Z_to_bv 64 0 /\
  register_lookup mepc s = Z_to_bv 64 0 /\
  register_lookup mcause s = Z_to_bv 64 0 /\
  register_lookup mtval s = Z_to_bv 64 0 /\
  register_lookup nextPC s = Z_to_bv 64 0 /\
  register_lookup minstret_increment s = false /\
  (forall i, 3 <= i < 32 ->
    vec_access_dec (register_lookup mhpmcounter s) i = Z_to_bv 64 0) /\
  (forall a, a < 0x80000000 \/ 0x80000004 <= a -> witness_mem a = Z_to_bv 8 0).
Proof.
  cbv zeta.
  assert (P : InitialProfile (fun _ => Z_to_bv 8 0) witness_words pending
    witness_mem (witness_regs pending)) by apply initial_profile.
  repeat split; try reflexivity.
  - intros i Hi. rewrite (entry_gpr _ _ _ _ _ P i Hi).
    destruct (i =? 0) eqn:E; [apply Z.eqb_eq in E; subst |]; reflexivity.
  - intros i Hi. exact (proj1 (entry_hpm _ _ _ _ _ P i Hi)).
  - exact (entry_ram _ _ _ _ _ P).
Qed.

Print Assumptions profile_start.
Print Assumptions witness_start.
Print Assumptions full_word.
Print Assumptions time_shadow.
Print Assumptions hpm_dispatch.
Print Assumptions counter_aliases.
Print Assumptions profile_extensions.
Print Assumptions fixed_isa.
Print Assumptions counter_access.
Print Assumptions inactive_hpm.
Print Assumptions accepted_cause.
Print Assumptions accepted_epc.
Print Assumptions initial_profile.
Print Assumptions legal_start.
Print Assumptions witness_profile.
Print Assumptions witness_inputs.
