(* K0.11 in Rocq. One small profile, only to exercise the definitions. No number is a proposal. *)
From Stdlib Require Import NArith ZArith List.
From stdpp Require Import base decidable finite option list bitvector.definitions.
From K11 Require Import Shared.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

(* Decide the parts of Checked by going through all roles, clients, keys, parts and slots. *)
#[export] Instance role_eq : EqDecision Role. Proof. solve_decision. Defined.
#[export] Instance client_eq : EqDecision Client. Proof. solve_decision. Defined.
#[export] Instance key_eq : EqDecision ReadKey. Proof. solve_decision. Defined.
#[export] Instance access_kind_eq : EqDecision AccessKind. Proof. solve_decision. Defined.
#[export] Instance part_eq : EqDecision Part. Proof. solve_decision. Defined.
#[export] Instance page_eq : EqDecision Page. Proof. solve_decision. Defined.
#[export] Instance slot_eq : EqDecision ScheduleSlot. Proof. solve_decision. Defined.
Local Ltac by_listing := apply (bool_decide_unpack _); vm_compute; exact I.
Local Ltac all_listed := first [by_listing | intros []; by_listing | intros [| | | | | | | | |[]|[]]; by_listing].
#[export] Program Instance role_finite : Finite Role := {| enum := [RoleA; RoleB; RoleS] |}.
Solve Obligations with all_listed.
#[export] Program Instance client_finite : Finite Client := {| enum := [ClientA; ClientB] |}.
Solve Obligations with all_listed.
#[export] Program Instance key_finite : Finite ReadKey := {| enum := [Key0; Key2] |}.
Solve Obligations with all_listed.
#[export] Program Instance access_kind_finite : Finite AccessKind := {| enum := [ReadOp; WriteOp; ExecuteOp] |}.
Solve Obligations with all_listed.
#[export] Program Instance page_finite : Finite Page := {| enum := [BootPage; ScratchPage; StackPage; InputPage] |}.
Solve Obligations with all_listed.
#[export] Program Instance slot_finite : Finite ScheduleSlot := {| enum := [SlotA; ServeA; SlotB; ServeB] |}.
Solve Obligations with all_listed.
Definition all_parts : list Part :=
  [Boot; Text; FixedData; KernelState; Stack; Scratch; Input; StorePart; GrantsPart;
   CodePart RoleA; CodePart RoleB; CodePart RoleS; DataPart RoleA; DataPart RoleB; DataPart RoleS].
#[export] Program Instance part_finite : Finite Part := {| enum := all_parts |}.
Solve Obligations with all_listed.

#[export] Instance shape_decision C : Decision (Shape C). Proof. unfold Shape. apply _. Defined.
#[export] Instance budget_decision c b : Decision (BudgetOK c b). Proof. unfold BudgetOK. apply _. Defined.
#[export] Instance fits_decision f L : Decision (Fits f L). Proof. unfold Fits. apply _. Defined.
#[export] Instance loadable_decision L p : Decision (Loadable L p). Proof. unfold Loadable. apply _. Defined.
#[export] Instance grants_decision t : Decision (GrantsFormed t).
Proof.
  unfold GrantsFormed. apply forall_dec; intros x. apply forall_dec; intros k. destruct granted_pair; apply _.
Defined.
Ltac decided := apply (bool_decide_eq_true_1 _); vm_compute; reflexivity.
Ltac refuted := apply (bool_decide_eq_false_1 _); vm_compute; reflexivity.

(* A part of 4096 bytes has exactly the guard of 4096 bytes behind it. *)
Definition example_layout : Layout :=
  let whole n := extent (ram_base + 0x2000 * n) 4096 in
  {| boot_at := whole 0; text_at := whole 1; fixed_at := whole 2; state_at := whole 3; stack_at := whole 4;
     scratch_at := whole 5; input_at := whole 6; store_at := whole 7; grants_at := whole 8;
     code_a_at := extent (ram_base + 0x2000 * 9) 8; code_b_at := extent (ram_base + 0x2000 * 10) 8;
     code_s_at := whole 11; data_a_at := whole 12; data_b_at := whole 13; data_s_at := whole 14 |}.
Definition example_footprint : KernelFootprint :=
  {| needed_size := fun p =>
       match p with
       | KernelState | Stack | Scratch | DataPart _ | CodePart RoleA | CodePart RoleB => 0
       | _ => 64
       end;
     part_alignment := 16;
     guard_gap := 4096 |}.
(* Every bound is met exactly: 7 + 7 + 10 * 5 = 64 and 64 + 12 = 76. *)
Definition example_demand : Demand :=
  {| opening_demand := 7; admission_demand := 7; user_demand := 10; service_demand := 25; transition_demand := 12;
     guard_demand := 76 |}.
Definition example_costs : Costs :=
  {| hardware := {| instruction_cost := 2; access_cost := 3; timer_cost := 1; delivery_cost := 4; pending_delay := 1;
                    stall_bound := 2 |};
     software := fun r =>
       match r with
       | BootRoutine | ResetRoutine => 2
       | TrapRoutine | CleanupRoutine => 3
       | SwitchRoutine => 4
       | ServiceRoutine => 10
       end;
     demand := example_demand |}.

Definition number_byte (n : N) : bv 8 := Z_to_bv 8 (Z.of_N n).
Definition example_grant (g : option Grant) : ByteString :=
  match g with None => map number_byte [0; 0; 0] | Some (tenant, key) => map number_byte [1; tenant; key] end.
Definition example_value (v : option (bv 32)) : ByteString :=
  match v with
  | None => map number_byte [0; 0; 0; 0; 0]
  | Some w => number_byte 1 :: map (fun unit => Z_to_bv 8 (bv_unsigned w / unit)) [1; 256; 65536; 16777216]%Z
  end.
Definition example_row (r : StoreRow) : ByteString :=
  example_value (cell0 r) ++ example_value (cell1 r) ++ example_value (cell2 r).
Definition example_grants (g : Grants) : ByteString := example_grant (grant0 g) ++ example_grant (grant2 g).
Definition example_profile : Profile :=
  {| profile_revision := 1;
     costs := example_costs;
     kernel_footprint := example_footprint;
     boot_bytes := fun _ => map number_byte [0x13; 0; 0; 0];
     text_bytes := fun _ => map number_byte [0x73; 0; 0; 0];
     fixed_bytes := fun _ => [number_byte 2];
     service_bytes := fun v _ =>
       [number_byte (match v with None => 3 | Some SynchronousFault => 4 | Some ExpiryFault => 5 end)];
     manifest_bytes := fun C => [number_byte (candidate_revision C)];
     store_bytes := fun D => example_row (D ClientA) ++ example_row (D ClientB);
     grant_bytes := fun t => example_grants (t ClientA) ++ example_grants (t ClientB) |}.

(* A fills its code part, B leaves four bytes of padding. *)
Definition example_programs : Each ClientProgram := per_client
  {| program_code := map number_byte [0x6f; 0; 0; 0; 0x13; 0; 0; 0]; program_data := [number_byte 7];
     program_entry := part_start example_layout (CodePart RoleA) |}
  {| program_code := map number_byte [0x6f; 0; 0; 0]; program_data := [];
     program_entry := part_start example_layout (CodePart RoleB) |}.
Definition example_policy : Policy :=
  {| approve_a0 := true; approve_a2 := true; approve_b0 := true;
     policy_store := per_client (store_row (Some (Z_to_bv 32 10)) (Some (Z_to_bv 32 11)) (Some (Z_to_bv 32 12)))
       (store_row None None None);
     policy_data := initial_data example_programs |}.
Definition production : Candidate :=
  {| candidate_revision := 1; subjects := [0; 1; 2]; routes := [(0, 2); (1, 2)];
     requested_access := fun r op p => authorised r op (object_of p);
     candidate_layout := example_layout; first_slot := SlotA;
     slot_lengths := {| ticks_a := 64; ticks_serve_a := 25; ticks_b := 64; ticks_serve_b := 25 |};
     client_programs := example_programs; candidate_store := policy_store example_policy;
     candidate_grants := policy_table example_policy |}.
Definition mismatched (case : GrantCase) : Candidate :=
  regranted production (with_mismatch case (policy_table example_policy)).

Theorem matched_checked : Checked example_profile production.
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); [decided | reflexivity | decided | decided | decided |].
  decided.
Qed.
Print Assumptions matched_checked.

(* The mandatory control has to fail here, in the last step. *)
Theorem mismatched_checked : Checked example_profile (mismatched Case6).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); [decided | reflexivity | decided | decided | decided |].
  decided.
Qed.
Print Assumptions mismatched_checked.
