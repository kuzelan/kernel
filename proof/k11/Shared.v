(* K0.11 in Rocq. The definitions shared by every later step (contract v0.5.1): who may do what, the policy, the
   manifest, the layout, the costs and the bytes of an image. This file knows no machine. No build, proof,
   certificate, checker's answer or boot is an input. *)
From Stdlib Require Import NArith ZArith List.
From stdpp Require Import base decidable finite list bitvector.definitions.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

Definition ByteString := list (bv 8).

(* K0.1's authority relation. *)
Inductive Role := RoleA | RoleB | RoleS.
Inductive AccessKind := ReadOp | WriteOp | ExecuteOp.
Inductive Object :=
  CodeOf (owner : Role) | DataOf (owner : Role) | StoreObject | GrantsObject | KernelObject | DeviceObject.
Definition same_role (r s : Role) : bool :=
  match r, s with RoleA, RoleA | RoleB, RoleB | RoleS, RoleS => true | _, _ => false end.
Definition authorised (r : Role) (op : AccessKind) (o : Object) : bool :=
  match op, o with
  | (ReadOp | ExecuteOp), CodeOf owner | (ReadOp | WriteOp), DataOf owner => same_role r owner
  | ReadOp, (StoreObject | GrantsObject) => same_role r RoleS
  | _, _ => false
  end.

Inductive Client := ClientA | ClientB.
(* The two keys that can be granted. Key 1 never is. *)
Inductive ReadKey := Key0 | Key2.
Inductive Cell := Cell0 | Cell1 | Cell2.
Definition role_of (x : Client) : Role := match x with ClientA => RoleA | ClientB => RoleB end.
Definition client_number (x : Client) : N := match x with ClientA => 0 | ClientB => 1 end.
Definition key_number (k : ReadKey) : N := match k with Key0 => 0 | Key2 => 2 end.
Definition key_cell (k : ReadKey) : Cell := match k with Key0 => Cell0 | Key2 => Cell2 end.

(* Stores, tables, layouts, slots and client data are records and not functions, so that equal entries make them
   equal without an axiom. *)
Record Each (X : Type) := per_client { for_A : X; for_B : X }.
Arguments per_client {X} _ _.
Arguments for_A {X} _.
Arguments for_B {X} _.
Definition of_client {X} (e : Each X) (x : Client) : X := match x with ClientA => for_A e | ClientB => for_B e end.
Coercion of_client : Each >-> Funclass.

Record StoreRow := store_row { cell0 : option (bv 32); cell1 : option (bv 32); cell2 : option (bv 32) }.
Definition KeyStore := Each StoreRow.
Definition stored_value (D : KeyStore) (x : Client) (j : Cell) : option (bv 32) :=
  match j with Cell0 => cell0 (D x) | Cell1 => cell1 (D x) | Cell2 => cell2 (D x) end.

(* A candidate can write down any pair (tenant, key), matching or not. *)
Definition Grant := (N * N)%type.
Record Grants := grants_for { grant0 : option Grant; grant2 : option Grant }.
Definition GrantTable := Each Grants.
Definition granted_pair (t : GrantTable) (x : Client) (k : ReadKey) : option Grant :=
  match k with Key0 => grant0 (t x) | Key2 => grant2 (t x) end.
Definition tabulate (f : Client -> ReadKey -> option Grant) : GrantTable :=
  per_client (grants_for (f ClientA Key0) (f ClientA Key2)) (grants_for (f ClientB Key0) (f ClientB Key2)).

(* The reviewed intent: the grants, the store and each client's initial data. It has no way to say (B,2) or a
   mismatched pair. *)
Record Policy := {
  approve_a0 : bool;
  approve_a2 : bool;
  approve_b0 : bool;
  policy_store : KeyStore;
  policy_data : Each ByteString
}.
Definition approves (P : Policy) (x : Client) (k : ReadKey) : bool :=
  match x, k with
  | ClientA, Key0 => approve_a0 P
  | ClientA, Key2 => approve_a2 P
  | ClientB, Key0 => approve_b0 P
  | ClientB, Key2 => false
  end.
Definition matching (x : Client) (k : ReadKey) : Grant := (client_number x, key_number k).
Definition policy_table (P : Policy) : GrantTable :=
  tabulate (fun x k => if approves P x k then Some (matching x k) else None).

(* Memory. Each part belongs to one object of K0.1. *)
Inductive Part := Boot | Text | FixedData | KernelState | Stack | Scratch | Input | StorePart | GrantsPart
  | CodePart (r : Role) | DataPart (r : Role).
Definition all_parts : list Part :=
  [Boot; Text; FixedData; KernelState; Stack; Scratch; Input; StorePart; GrantsPart;
   CodePart RoleA; CodePart RoleB; CodePart RoleS; DataPart RoleA; DataPart RoleB; DataPart RoleS].
Definition object_of (p : Part) : Object :=
  match p with
  | CodePart r => CodeOf r
  | DataPart r => DataOf r
  | StorePart => StoreObject
  | GrantsPart => GrantsObject
  | _ => KernelObject
  end.
Definition is_window (p : Part) : bool :=
  existsb (fun r => existsb (fun op => authorised r op (object_of p)) [ReadOp; WriteOp; ExecuteOp])
    [RoleA; RoleB; RoleS].

(* The pages that K0.2 observes. *)
Inductive Page := BootPage | ScratchPage | StackPage | InputPage.
Definition page_part (r : Page) : Part :=
  match r with BootPage => Boot | ScratchPage => Scratch | StackPage => Stack | InputPage => Input end.

Record Extent := extent { extent_start : N; extent_size : N }.
Definition in_extent (e : Extent) (a : N) : Prop := extent_start e <= a /\ a < extent_start e + extent_size e.
Record Layout := {
  boot_at : Extent; text_at : Extent; fixed_at : Extent; state_at : Extent; stack_at : Extent; scratch_at : Extent;
  input_at : Extent; store_at : Extent; grants_at : Extent;
  code_a_at : Extent; code_b_at : Extent; code_s_at : Extent; data_a_at : Extent; data_b_at : Extent; data_s_at : Extent
}.
Definition place_of (L : Layout) (p : Part) : Extent :=
  match p with
  | Boot => boot_at L | Text => text_at L | FixedData => fixed_at L | KernelState => state_at L | Stack => stack_at L
  | Scratch => scratch_at L | Input => input_at L | StorePart => store_at L | GrantsPart => grants_at L
  | CodePart RoleA => code_a_at L | CodePart RoleB => code_b_at L | CodePart RoleS => code_s_at L
  | DataPart RoleA => data_a_at L | DataPart RoleB => data_b_at L | DataPart RoleS => data_s_at L
  end.
Definition part_start (L : Layout) (p : Part) : N := extent_start (place_of L p).
Definition part_size (L : Layout) (p : Part) : N := extent_size (place_of L p).
Definition in_part (L : Layout) (p : Part) (a : N) : Prop := in_extent (place_of L p) a.

(* K0.2's RAM below the FDT. *)
Definition ram_base : N := 0x80000000.
Definition fdt : N := 0x87e00000.
Record KernelFootprint := { needed_size : Part -> N; part_alignment : N; guard_gap : N }.
Definition Fits (f : KernelFootprint) (L : Layout) : Prop :=
  part_start L Boot = ram_base /\
  (forall p, needed_size f p <= part_size L p /\ part_start L p mod part_alignment f = 0 /\
    ram_base <= part_start L p /\ part_start L p + part_size L p <= fdt) /\
  (forall p q, p <> q ->
    part_start L p + part_size L p + guard_gap f <= part_start L q \/
    part_start L q + part_size L q + guard_gap f <= part_start L p) /\
  (forall r, 4096 <= part_size L (page_part r)) /\
  (forall p, is_window p = true ->
    8 <= part_size L p /\ part_size L p = 2 ^ N.log2 (part_size L p) /\ part_start L p mod part_size L p = 0).

(* Costs. Only the hardware part may be assumed, by Env. *)
Record Hardware := {
  instruction_cost : N; access_cost : N; timer_cost : N; delivery_cost : N; pending_delay : N; stall_bound : N
}.
Inductive Routine := BootRoutine | TrapRoutine | SwitchRoutine | ResetRoutine | ServiceRoutine | CleanupRoutine.
Record Demand := {
  opening_demand : N; admission_demand : N; user_demand : N; service_demand : N; transition_demand : N; guard_demand : N
}.
Record Costs := { hardware : Hardware; software : Routine -> N; demand : Demand }.
Inductive Operation := InstructionStep | AccessStep | TimerStep | DeliveryStep.
Definition cost_bound (h : Hardware) (o : Operation) : N :=
  match o with
  | InstructionStep => instruction_cost h
  | AccessStep => access_cost h
  | TimerStep => timer_cost h
  | DeliveryStep => delivery_cost h
  end.

(* An outside event is a foreign write, a reset or a hardware failure. *)
Inductive TimedEvent := Outside | Took (o : Operation) (cost : N).
Definition event_ticks (e : TimedEvent) : N := match e with Outside => 0 | Took _ t => t end.
Definition total_ticks (run : list TimedEvent) : N := fold_right (fun e n => event_ticks e + n) 0 run.
Definition event_within (h : Hardware) (e : TimedEvent) : Prop :=
  match e with Outside => False | Took o t => t <= cost_bound h o end.
Definition Env (h : Hardware) (run : list TimedEvent) : Prop :=
  (forall e, In e run -> event_within h e) /\
  forall before span after, run = before ++ span ++ after -> stall_bound h <= N.of_nat (length span) ->
    1 <= total_ticks span.

Inductive ScheduleSlot := SlotA | ServeA | SlotB | ServeB.
Record Slots := { ticks_a : N; ticks_serve_a : N; ticks_b : N; ticks_serve_b : N }.
Definition slot_ticks (b : Slots) (s : ScheduleSlot) : N :=
  match s with SlotA => ticks_a b | ServeA => ticks_serve_a b | SlotB => ticks_b b | ServeB => ticks_serve_b b end.
Definition own_slot (x : Client) : ScheduleSlot := match x with ClientA => SlotA | ClientB => SlotB end.
Definition service_slot (x : Client) : ScheduleSlot := match x with ClientA => ServeA | ClientB => ServeB end.
(* One ordinary user instruction at worst-case cost. *)
Definition ordinary (h : Hardware) : N := instruction_cost h + access_cost h.
Definition BudgetOK (c : Costs) (b : Slots) : Prop :=
  0 < user_demand (demand c) /\
  (forall x,
    opening_demand (demand c) + admission_demand (demand c) + user_demand (demand c) * ordinary (hardware c)
      <= slot_ticks b (own_slot x) /\
    service_demand (demand c) <= slot_ticks b (service_slot x)) /\
  forall s, slot_ticks b s + transition_demand (demand c) <= guard_demand (demand c) /\
    slot_ticks b s + guard_demand (demand c) < 2 ^ 64.

(* Each client needs two identifiers and enough for its longest release history. *)
Definition EnoughIds (limit history : Client -> N) : Prop := forall x, 2 <= limit x /\ history x <= limit x.

Record ClientProgram := { program_code : ByteString; program_data : ByteString; program_entry : N }.
(* The candidate can claim anything, a fourth subject or another route too. *)
Record Candidate := {
  candidate_revision : N;
  subjects : list N;
  routes : list (N * N);
  requested_access : Role -> AccessKind -> Part -> bool;
  candidate_layout : Layout;
  first_slot : ScheduleSlot;
  slot_lengths : Slots;
  client_programs : Each ClientProgram;
  candidate_store : KeyStore;
  candidate_grants : GrantTable
}.

Inductive ServiceFault := SynchronousFault | ExpiryFault.
(* The trusted, versioned profile. A candidate chooses none of it. The service without a fault is the production one. *)
Record Profile := {
  profile_revision : N;
  costs : Costs;
  kernel_footprint : KernelFootprint;
  boot_bytes : Layout -> ByteString;
  text_bytes : Layout -> ByteString;
  fixed_bytes : Layout -> ByteString;
  service_bytes : option ServiceFault -> Layout -> ByteString;
  manifest_bytes : Candidate -> ByteString;
  store_bytes : KeyStore -> ByteString;
  grant_bytes : GrantTable -> ByteString
}.

Definition Shape (C : Candidate) : Prop :=
  subjects C = [0; 1; 2] /\ routes C = [(0, 2); (1, 2)] /\
  forall r op p, requested_access C r op p = authorised r op (object_of p).
Definition Loadable (L : Layout) (program : Each ClientProgram) : Prop := forall x,
  N.of_nat (length (program_code (program x))) <= part_size L (CodePart (role_of x)) /\
  N.of_nat (length (program_data (program x))) <= part_size L (DataPart (role_of x)) /\
  program_entry (program x) mod 4 = 0 /\ part_start L (CodePart (role_of x)) <= program_entry (program x) /\
  program_entry (program x) + 4 <= part_start L (CodePart (role_of x)) + N.of_nat (length (program_code (program x))).
(* The shared premise on grants. It must not compare a grant with its request. *)
Definition GrantsFormed (t : GrantTable) : Prop := forall x k,
  match granted_pair t x k with Some g => fst g < 256 /\ snd g < 256 | None => True end.
Definition Checked (T : Profile) (C : Candidate) : Prop :=
  Shape C /\ candidate_revision C = profile_revision T /\ BudgetOK (costs T) (slot_lengths C) /\
  Fits (kernel_footprint T) (candidate_layout C) /\
  Loadable (candidate_layout C) (client_programs C) /\ GrantsFormed (candidate_grants C).

Definition initial_data (program : Each ClientProgram) : Each ByteString :=
  per_client (program_data (program ClientA)) (program_data (program ClientB)).
(* A policy fixes no client code, entry address, layout, phase or slot length. *)
Definition Agrees (P : Policy) (C : Candidate) : Prop :=
  candidate_grants C = policy_table P /\ candidate_store C = policy_store P /\
  initial_data (client_programs C) = policy_data P.
Definition Valid (T : Profile) (P : Policy) (C : Candidate) : Prop := Checked T C /\ Agrees P C.

(* What K0.4 reads out of an image file, and where K0.2's four pages start. *)
Record Image := { image_byte : N -> option (bv 8); image_page : Page -> N }.
Definition content (T : Profile) (v : option ServiceFault) (C : Candidate) (D : KeyStore) (G : GrantTable)
    (data : Each ByteString) (p : Part) : ByteString :=
  match p with
  | Boot => boot_bytes T (candidate_layout C)
  | Text => text_bytes T (candidate_layout C)
  | FixedData => fixed_bytes T (candidate_layout C)
  | KernelState | Stack | Scratch | DataPart RoleS => []
  | Input => manifest_bytes T C
  | StorePart => store_bytes T D
  | GrantsPart => grant_bytes T G
  | CodePart RoleA => program_code (client_programs C ClientA)
  | CodePart RoleB => program_code (client_programs C ClientB)
  | CodePart RoleS => service_bytes T v (candidate_layout C)
  | DataPart RoleA => data ClientA
  | DataPart RoleB => data ClientB
  end.
(* A part holds its content, then zeros. *)
Definition pad (l : ByteString) (j : N) : bv 8 := nth (N.to_nat j) l (Z_to_bv 8 0).
Definition HoldsBytes (L : Layout) (bytes : Part -> ByteString) (I : Image) : Prop :=
  (forall p, N.of_nat (length (bytes p)) <= part_size L p /\
    forall j, j < part_size L p -> image_byte I (part_start L p + j) = Some (pad (bytes p) j)) /\
  (forall a b, image_byte I a = Some b -> exists p, in_part L p a) /\
  forall r, image_page I r = part_start L (page_part r).
(* Store, grants and initial data come from the policy here, and from C in Structural. *)
Definition Linked (T : Profile) (P : Policy) (C : Candidate) (I : Image) : Prop :=
  HoldsBytes (candidate_layout C) (content T None C (policy_store P) (policy_table P) (policy_data P)) I.
Definition own_content (T : Profile) (v : option ServiceFault) (C : Candidate) : Part -> ByteString :=
  content T v C (candidate_store C) (candidate_grants C) (initial_data (client_programs C)).

(* Read-matrix cases 6 and 7. One slot of A gets a well-formed grant for A's other key. *)
Inductive GrantCase := Case6 | Case7.
Definition case_key (case : GrantCase) : ReadKey := match case with Case6 => Key0 | Case7 => Key2 end.
Definition case_grant (case : GrantCase) : Grant :=
  match case with Case6 => matching ClientA Key2 | Case7 => matching ClientA Key0 end.
Definition with_mismatch (case : GrantCase) (t : GrantTable) : GrantTable :=
  match case with
  | Case6 => per_client (grants_for (Some (case_grant Case6)) (grant2 (t ClientA))) (t ClientB)
  | Case7 => per_client (grants_for (grant0 (t ClientA)) (Some (case_grant Case7))) (t ClientB)
  end.
Definition regranted (C : Candidate) (t : GrantTable) : Candidate :=
  {| candidate_revision := candidate_revision C; subjects := subjects C; routes := routes C;
     requested_access := requested_access C; candidate_layout := candidate_layout C; first_slot := first_slot C;
     slot_lengths := slot_lengths C; client_programs := client_programs C; candidate_store := candidate_store C;
     candidate_grants := t |}.

Record Deployment := {
  deployed_policy : Policy;
  deployed_layout : Layout;
  deployed_phase : ScheduleSlot;
  deployed_slots : Slots;
  deployed_programs : Each ClientProgram
}.
Definition Supported (T : Profile) (d : Deployment) : Prop :=
  Fits (kernel_footprint T) (deployed_layout d) /\ Loadable (deployed_layout d) (deployed_programs d) /\
  BudgetOK (costs T) (deployed_slots d) /\ initial_data (deployed_programs d) = policy_data (deployed_policy d).
Definition deployed (P : Policy) (C : Candidate) : Deployment :=
  {| deployed_policy := P; deployed_layout := candidate_layout C; deployed_phase := first_slot C;
     deployed_slots := slot_lengths C;
     deployed_programs := client_programs C |}.

(* G(X). A mismatched grant gives access to nothing. *)
Definition Granted (t : GrantTable) (x : Client) (k : ReadKey) : Prop := granted_pair t x k = Some (matching x k).
Definition Alike (t : GrantTable) (x : Client) (D D' : KeyStore) : Prop :=
  forall k, Granted t x k -> stored_value D x (key_cell k) = stored_value D' x (key_cell k).

(* Obligations of later rows. *)
Definition Sized (T : Profile) : Prop := forall v C, Checked T C -> forall p,
  (forall x, p <> CodePart (role_of x) /\ p <> DataPart (role_of x)) ->
  N.of_nat (length (own_content T v C p)) <= needed_size (kernel_footprint T) p.
Definition Faithful (T : Profile) : Prop :=
  (forall D D', (forall j, pad (store_bytes T D) j = pad (store_bytes T D') j) -> D = D') /\
  forall G G', GrantsFormed G -> GrantsFormed G' ->
    (forall j, pad (grant_bytes T G) j = pad (grant_bytes T G') j) -> G = G'.
Definition Distinct (T : Profile) : Prop := forall L case, Fits (kernel_footprint T) L ->
  exists j, pad (service_bytes T (Some case) L) j <> pad (service_bytes T None L) j.
Definition Priced (c : Costs) : Prop :=
  let turn := software c TrapRoutine + software c SwitchRoutine in
  turn <= opening_demand (demand c) /\ turn <= admission_demand (demand c) /\
  turn + software c ResetRoutine + software c ServiceRoutine + software c TrapRoutine + software c CleanupRoutine
    <= service_demand (demand c) /\
  pending_delay (hardware c) + delivery_cost (hardware c) + turn <= transition_demand (demand c).
(* paths r holds the runs of the linked code of routine r, finished or not. *)
Definition Derived (c : Costs) (paths : Routine -> list TimedEvent -> Prop) : Prop :=
  forall r run, paths r run -> Env (hardware c) run -> total_ticks run <= software c r.
Definition Nonempty (T : Profile) : Prop := exists d, Supported T d.
