(* K2.1. Three deployments. Each policy is written out: the grants, the store values and the clients' initial data. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base decidable finite list bitvector.definitions.
From K11 Require Import Shared Sample Facts.
From K2 Require Import Outline Writer.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

Definition least_policy : Policy :=
  let empty_row := store_row None None None in
  {| approve_a0 := false; approve_a2 := false; approve_b0 := false;
     policy_store := per_client empty_row empty_row; policy_data := per_client [] [] |}.
Definition larger_policy : Policy :=
  {| approve_a0 := true; approve_a2 := true; approve_b0 := true;
     policy_store := per_client (store_row (Some (Z_to_bv 32 10)) (Some (Z_to_bv 32 11)) (Some (Z_to_bv 32 12)))
       (store_row (Some (Z_to_bv 32 7)) None None);
     policy_data := per_client (map number_byte [1; 2; 3; 4; 5]) (map number_byte [6; 7; 8]) |}.
Definition restricted_policy : Policy :=
  {| approve_a0 := true; approve_a2 := false; approve_b0 := true;
     policy_store := policy_store larger_policy; policy_data := policy_data larger_policy |}.

(* Set each slot to its demand. The larger example gives ServeA the guard less the transition. *)
Definition least_slots (c : Costs) : Slots :=
  let d := demand c in
  let n := opening_demand d + admission_demand d + user_demand d * ordinary (hardware c) in
  {| ticks_a := n; ticks_serve_a := service_demand d; ticks_b := n; ticks_serve_b := service_demand d |}.
Definition larger_slots (c : Costs) : Slots :=
  let b := least_slots c in let d := demand c in
  {| ticks_a := ticks_a b; ticks_serve_a := guard_demand d - transition_demand d;
     ticks_b := ticks_b b; ticks_serve_b := ticks_serve_b b |}.

(* n copies of jal x0, 0. *)
Definition spin_code (n : nat) : ByteString := concat (repeat (map number_byte [0x6f; 0; 0; 0]) n).
Definition least_deployment (c : Costs) : Deployment :=
  let program r := {| program_code := spin_code 1; program_data := [];
                      program_entry := part_start example_layout (CodePart r) |} in
  {| deployed_policy := least_policy; deployed_layout := example_layout; deployed_phase := SlotA;
     deployed_slots := least_slots c; deployed_programs := per_client (program RoleA) (program RoleB) |}.

Definition larger_layout : Layout :=
  {| boot_at := extent 0x80000000 0x3000; text_at := extent 0x80010000 0x5010; fixed_at := extent 0x80020000 0x1230;
     state_at := extent 0x80030000 0x2008; stack_at := extent 0x80040000 0x4010;
     scratch_at := extent 0x80050000 0x1800; input_at := extent 0x80060000 0x1c00;
     store_at := extent 0x80070000 0x1000; grants_at := extent 0x80072000 0x1000;
     code_a_at := extent 0x80100000 0x80000; code_b_at := extent 0x87d00000 0x40000;
     code_s_at := extent 0x80200000 0x8000; data_a_at := extent 0x80240000 0x40000;
     data_b_at := extent 0x80080000 0x20000; data_s_at := extent 0x80300000 0x2000 |}.
Definition larger_programs : Each ClientProgram := per_client
  {| program_code := spin_code 5; program_data := map number_byte [1; 2; 3; 4; 5]; program_entry := 0x80100008 |}
  {| program_code := spin_code 3; program_data := map number_byte [6; 7; 8]; program_entry := 0x87d00004 |}.
Definition larger_deployment (c : Costs) : Deployment :=
  {| deployed_policy := larger_policy; deployed_layout := larger_layout; deployed_phase := ServeB;
     deployed_slots := larger_slots c; deployed_programs := larger_programs |}.
Definition restricted_deployment (c : Costs) : Deployment :=
  {| deployed_policy := restricted_policy; deployed_layout := larger_layout; deployed_phase := ServeB;
     deployed_slots := larger_slots c; deployed_programs := larger_programs |}.

Definition Roomy (f : KernelFootprint) (L : Layout) : Prop :=
  (forall p, needed_size f p <= part_size L p) /\ 4096 mod part_alignment f = 0 /\ guard_gap f <= 4096.
Definition Affordable (c : Costs) (b : Slots) : Prop :=
  0 < user_demand (demand c) /\
  forall s, slot_ticks b s + transition_demand (demand c) <= guard_demand (demand c) /\
    slot_ticks b s + guard_demand (demand c) < 2 ^ 64.

(* A layout that fits with 4096-byte alignment and gaps fits any Roomy footprint. *)
Lemma roomy_fits f L : Roomy f L ->
  Fits {| needed_size := fun _ => 0; part_alignment := 4096; guard_gap := 4096 |} L -> Fits f L.
Proof.
  intros [N [A G]] [B [F [D R]]]. split; [exact B |]. split; [|split; [|exact R]].
  - intros p. destruct (F p) as [_ [M H]]. split; [exact (N p) |]. split; [|exact H].
    apply N.Lcm0.mod_divide in A, M. apply N.Lcm0.mod_divide. exact (N.divide_trans _ _ _ A M).
  - intros p q H. specialize (D p q H). cbn [guard_gap] in D. lia.
Qed.

Theorem least_valid T : Roomy (kernel_footprint T) example_layout ->
  Affordable (costs T) (least_slots (costs T)) ->
  Valid T least_policy (manifest_for T (least_deployment (costs T))).
Proof.
  intros R [U B]. refine (manifest_valid T (least_deployment (costs T)) _).
  split; [apply roomy_fits; [exact R | decided] |]. split; [decided |]. split; [|reflexivity].
  split; [exact U |]. split; [intros []; split; reflexivity | exact B].
Qed.

(* The bound for ServeB gives enough time for ServeA. *)
Lemma larger_supported T : Roomy (kernel_footprint T) larger_layout ->
  Affordable (costs T) (larger_slots (costs T)) -> Supported T (larger_deployment (costs T)).
Proof.
  intros R [U B]. split; [apply roomy_fits; [exact R | decided] |]. split; [decided |]. split; [|reflexivity].
  split; [exact U |]. split; [|exact B]. intros []; split; try reflexivity.
  pose proof (proj1 (B ServeB)) as H.
  cbn [slot_ticks service_slot deployed_slots larger_deployment larger_slots least_slots ticks_serve_a ticks_serve_b]
    in H |- *. lia.
Qed.

Theorem larger_valid T : Roomy (kernel_footprint T) larger_layout ->
  Affordable (costs T) (larger_slots (costs T)) ->
  Valid T larger_policy (manifest_for T (larger_deployment (costs T))).
Proof. intros R B. exact (manifest_valid T _ (larger_supported T R B)). Qed.

Theorem restricted_valid T : Roomy (kernel_footprint T) larger_layout ->
  Affordable (costs T) (larger_slots (costs T)) ->
  Valid T restricted_policy (manifest_for T (restricted_deployment (costs T))).
Proof. intros R B. exact (manifest_valid T (restricted_deployment (costs T)) (larger_supported T R B)). Qed.

(* The sample footprint and costs meet both sets of bounds. *)
Theorem sample_premises :
  Roomy example_footprint example_layout /\ Affordable example_costs (least_slots example_costs) /\
  Roomy example_footprint larger_layout /\ Affordable example_costs (larger_slots example_costs).
Proof. unfold Roomy, Affordable. decided. Qed.

(* The grant of A2 conflicts with the restricted policy. *)
Theorem larger_unapproved T : ~ Agrees restricted_policy (manifest_for T (larger_deployment (costs T))).
Proof. intros [G _]. discriminate G. Qed.

(* Withdrawing A2 leaves the string unchanged. *)
Theorem restriction_unseen T :
  write_manifest (manifest_for T (larger_deployment (costs T))) =
  write_manifest (manifest_for T (restricted_deployment (costs T))).
Proof. reflexivity. Qed.

(* The two columns of the format table, for the sample profile. *)
Theorem least_words :
  write_manifest (manifest_for example_profile (least_deployment (costs example_profile))) =
  listed_bytes [0x014e414c455a554b; 448; 3; 0; 1; 2; 2; 0; 2; 1; 2; 0x3028000000; 0x18140000000; 0xc0a01200000; 1;
   0x80000000; 0x1000; 0x80002000; 0x1000; 0x80004000; 0x1000; 0x80006000; 0x1000; 0x80008000; 0x1000;
   0x8000a000; 0x1000; 0x8000c000; 0x1000; 0x8000e000; 0x1000; 0x80010000; 0x1000;
   0x80012000; 8; 0x80014000; 8; 0x80016000; 0x1000; 0x80018000; 0x1000; 0x8001a000; 0x1000; 0x8001c000; 0x1000;
   0; 64; 25; 64; 25; 4; 0; 0x80012000; 4; 0; 0x80014000].
Proof. decided. Qed.

Theorem larger_words :
  write_manifest (manifest_for example_profile (larger_deployment (costs example_profile))) =
  listed_bytes [0x014e414c455a554b; 448; 3; 0; 1; 2; 2; 0; 2; 1; 2; 0x3028000000; 0x18140000000; 0xc0a01200000; 1;
   0x80000000; 0x3000; 0x80010000; 0x5010; 0x80020000; 0x1230; 0x80030000; 0x2008; 0x80040000; 0x4010;
   0x80050000; 0x1800; 0x80060000; 0x1c00; 0x80070000; 0x1000; 0x80072000; 0x1000;
   0x80100000; 0x80000; 0x87d00000; 0x40000; 0x80200000; 0x8000;
   0x80240000; 0x40000; 0x80080000; 0x20000; 0x80300000; 0x2000;
   3; 64; 64; 64; 25; 20; 5; 0x80100008; 12; 3; 0x87d00004].
Proof. decided. Qed.

(* The signature, version and byte count of the least example. *)
Theorem first_bytes :
  firstn 16 (write_manifest (manifest_for example_profile (least_deployment (costs example_profile)))) =
  map number_byte [0x4b; 0x55; 0x5a; 0x45; 0x4c; 0x41; 0x4e; 1; 0xc0; 1; 0; 0; 0; 0; 0; 0].
Proof. decided. Qed.

Print Assumptions roomy_fits.
Print Assumptions least_valid.
Print Assumptions larger_supported.
Print Assumptions larger_valid.
Print Assumptions restricted_valid.
Print Assumptions sample_premises.
Print Assumptions larger_unapproved.
Print Assumptions restriction_unseen.
Print Assumptions least_words.
Print Assumptions larger_words.
Print Assumptions first_bytes.
