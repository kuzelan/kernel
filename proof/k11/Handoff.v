(* K0.11 in Rocq. The state that a loader hands over, in the registers of the pinned model, and the predicates that
   speak of a state. *)
From Stdlib Require Import NArith ZArith List.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base.
From Riscv Require Import rv64d_types.
From K11 Require Import Shared.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

(* What K0.2 observes and the model has no register for. The four access flags speak of whole parts: all of boot,
   scratch and stack. The model does not know them and decides each access itself. *)
Record Board := {
  harts : N;
  has_isa : bool;
  can_fetch : bool;
  can_read_scratch : bool;
  can_write_scratch : bool;
  can_write_stack : bool;
  pmp_count : N;
  pmp_granularity : N;
  plic_enable : N -> bv 32;
  plic_threshold : bv 32
}.
Record HandoffState := { regs : regstate; board : Board; memory : Z -> bv 8 }.
Definition byte_at (s : HandoffState) (a : N) : bv 8 := memory s (Z.of_N a).

(* K0.2's boot envelope. It compares the first page of boot only. *)
Definition page_byte (I : Image) (r : Page) (j : N) : bv 8 :=
  match image_byte I (image_page I r + j) with Some b => b | None => Z_to_bv 8 0 end.
Definition Envelope (I : Image) (s : HandoffState) : Prop :=
  can_fetch (board s) = true /\ can_read_scratch (board s) = true /\ can_write_scratch (board s) = true /\
  harts (board s) = 1 /\ register_lookup PC (regs s) = Z_to_bv 64 0x80000000 /\
  register_lookup cur_privilege (regs s) = Machine /\ has_isa (board s) = true /\
  (bv_unsigned (register_lookup mstatus (regs s)) / 8 mod 2 = 0)%Z /\
  forall j, j < 4096 -> byte_at s (image_page I BootPage + j) = page_byte I BootPage j.

Definition Controls (r : regstate) : Prop :=
  register_lookup mie r = Z_to_bv 64 0 /\
  (register_lookup mip r = Z_to_bv 64 0x80 \/ register_lookup mip r = Z_to_bv 64 0) /\
  register_lookup mtvec r = Z_to_bv 64 0 /\ register_lookup menvcfg r = Z_to_bv 64 0 /\
  register_lookup mcounteren r = Z_to_bv 32 0 /\ register_lookup mcountinhibit r = Z_to_bv 32 0 /\
  forall i, (3 <= i < 32)%Z -> vec_access_dec (register_lookup mhpmevent r) i = Z_to_bv 64 0.
Definition Identity (r : regstate) : Prop :=
  register_lookup marchid r = Z_to_bv 64 42 /\ register_lookup mhartid r = Z_to_bv 64 0 /\
  register_lookup mvendorid r = Z_to_bv 32 0 /\ register_lookup mimpid r = Z_to_bv 64 0 /\
  register_lookup mconfigptr r = Z_to_bv 64 0.
Definition Protection (s : HandoffState) : Prop :=
  (forall i, (0 <= i < 16)%Z -> vec_access_dec (register_lookup pmpcfg_n (regs s)) i = Z_to_bv 8 0 /\
    vec_access_dec (register_lookup pmpaddr_n (regs s)) i = Z_to_bv 64 0) /\
  pmp_count (board s) = 16 /\ pmp_granularity (board s) = 4.
Definition Devices (s : HandoffState) : Prop :=
  register_lookup msip (regs s) = Z_to_bv 32 0 /\ register_lookup mtimecmp (regs s) = Z_to_bv 64 0 /\
  plic_threshold (board s) = Z_to_bv 32 0 /\ forall i, i < 3 -> plic_enable (board s) i = Z_to_bv 32 0.
(* The registers, the four pages and then every byte of the image. *)
Definition Entry (I : Image) (s : HandoffState) : Prop :=
  (Envelope I s /\ can_write_stack (board s) = true /\
   register_lookup mstatus (regs s) = Z_to_bv 64 0x200000000 /\
   register_lookup misa (regs s) = Z_to_bv 64 0x8000000000100100 /\
   Controls (regs s) /\ Identity (regs s) /\ Protection s /\ Devices s /\
   forall j, j < 4096 ->
     byte_at s (image_page I ScratchPage + j) = Z_to_bv 8 0 /\ byte_at s (image_page I StackPage + j) = Z_to_bv 8 0 /\
     byte_at s (image_page I InputPage + j) = page_byte I InputPage j) /\
  forall a b, image_byte I a = Some b -> byte_at s a = b.

Definition Accepted (T : Profile) (P : Policy) (C : Candidate) (I : Image) (s : HandoffState) : Prop :=
  Valid T P C /\ Linked T P C I /\ Entry I s.
Definition Structural (T : Profile) (v : option ServiceFault) (C : Candidate) (I : Image) (s : HandoffState) : Prop :=
  Checked T C /\ HoldsBytes (candidate_layout C) (own_content T v C) I /\ Entry I s.
Definition Diagnostic (T : Profile) (case : GrantCase) (P : Policy) (C : Candidate) (I : Image) (s : HandoffState) :
    Prop :=
  Checked T C /\ candidate_grants C = with_mismatch case (policy_table P) /\ candidate_store C = policy_store P /\
  initial_data (client_programs C) = policy_data P /\
  HoldsBytes (candidate_layout C) (content T None C (policy_store P) (candidate_grants C) (policy_data P)) I /\
  Entry I s.
Definition FaultFixture (T : Profile) (case : ServiceFault) (C : Candidate) (I : Image) (s : HandoffState) : Prop :=
  (exists P, Valid T P C) /\ HoldsBytes (candidate_layout C) (own_content T (Some case) C) I /\ Entry I s.
Definition Buildable (T : Profile) (build : Deployment -> Candidate * Image) (load : Image -> HandoffState) : Prop :=
  forall d, Supported T d ->
    deployed (deployed_policy d) (fst (build d)) = d /\
    Accepted T (deployed_policy d) (fst (build d)) (snd (build d)) (load (snd (build d))).

Definition StepRelation := HandoffState -> TimedEvent -> HandoffState -> Prop.
Inductive TimedRun (step : StepRelation) : HandoffState -> list TimedEvent -> HandoffState -> Prop :=
| run_stop s : TimedRun step s [] s
| run_next s t u run e : TimedRun step s run t -> step t e u -> TimedRun step s (run ++ [e]) u.
(* What a target may fix: registers that K0.2's state does not have and Entry leaves open, and the three vectors in
   which Entry leaves entries open. The model has more such registers, and they stay free. *)
Definition platform_registers : list register := [
  R_HartState hart_state; R_bitvector_1 elp; R_bitvector_64 minstretcfg; R_bitvector_64 mcyclecfg;
  R_list_PMA_Region pma_regions; R_option_bitvector_64 htif_tohost_base; R_bitvector_64 medeleg; R_bitvector_64 mideleg;
  R_bitvector_64 hedeleg; R_bitvector_64 hideleg; R_bitvector_64 senvcfg; R_bitvector_64 mseccfg; R_bitvector_64 satp;
  R_bitvector_64 vtype; R_bitvector_1 sig_meip; R_bitvector_1 sig_seip; R_bitvector_1 sig_ssip; R_bitvector_1 sig_msip;
  R_bitvector_64 sig_hgeip; R_vector_1_Trigger triggers; R_vector_1_bitvector_64 tinfos;
  R_k03_pair_written_trigger_index written_trigger_index; R_k03_pair_written_event_index written_event_index;
  R_vector_32_bitvector_64 mhpmevent; R_vector_64_bitvector_8 pmpcfg_n; R_vector_64_bitvector_64 pmpaddr_n].
(* target says what the machine fixes in those registers. Whatever is Structural has to keep a start that satisfies it
   when only they change, so target cannot exclude an image, a grant or a value that K0.2 allows, such as a pending
   timer. A run counts until it first reaches the opening. *)
Definition BoundedBoot (T : Profile) (target : regstate -> Prop) (step : StepRelation)
    (opens : ScheduleSlot -> HandoffState -> Prop) : Prop :=
  Env (hardware (costs T)) [] /\
  (forall v C I s, Structural T v C I s -> exists r, target r /\
    (forall g, In g platform_registers \/ register_lookup g r = register_lookup g (regs s)) /\
    Structural T v C I {| regs := r; board := board s; memory := memory s |}) /\
  forall v C I s, Structural T v C I s -> target (regs s) -> forall run t,
    TimedRun (fun a e b => ~ opens (first_slot C) a /\ step a e b) s run t -> Env (hardware (costs T)) run ->
    total_ticks run <= software (costs T) BootRoutine /\
    (~ opens (first_slot C) t -> exists e u, step t e u /\ Env (hardware (costs T)) (run ++ [e])).
