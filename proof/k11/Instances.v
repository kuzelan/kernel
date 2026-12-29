(* K0.11 in Rocq. A satisfying and a failing instance of each predicate. Each failing one changes one thing in the
   example. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base decidable finite option list bitvector.definitions.
From SailStdpp Require Import Base.
From Riscv Require Import rv64d_types.
From K11 Require Import Shared Handoff Sample Facts.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope list_scope.

Definition clauses (T : Profile) (C : Candidate) : list bool :=
  [bool_decide (Shape C); bool_decide (candidate_revision C = profile_revision T);
   bool_decide (BudgetOK (costs T) (slot_lengths C)); bool_decide (Fits (kernel_footprint T) (candidate_layout C));
   bool_decide (Loadable (candidate_layout C) (client_programs C)); bool_decide (GrantsFormed (candidate_grants C))].
Definition candidate_with revision subjects routes access layout slots programs table : Candidate :=
  {| candidate_revision := revision; subjects := subjects; routes := routes; requested_access := access;
     candidate_layout := layout; first_slot := SlotA; slot_lengths := slots; client_programs := programs;
     candidate_store := policy_store example_policy; candidate_grants := table |}.
Definition resized (p : Part) (n : N) : Layout :=
  let at_ q := if decide (q = p) then extent (part_start example_layout q) n else place_of example_layout q in
  {| boot_at := at_ Boot; text_at := at_ Text; fixed_at := at_ FixedData; state_at := at_ KernelState;
     stack_at := at_ Stack; scratch_at := at_ Scratch; input_at := at_ Input; store_at := at_ StorePart;
     grants_at := at_ GrantsPart; code_a_at := at_ (CodePart RoleA); code_b_at := at_ (CodePart RoleB);
     code_s_at := at_ (CodePart RoleS); data_a_at := at_ (DataPart RoleA); data_b_at := at_ (DataPart RoleB);
     data_s_at := at_ (DataPart RoleS) |}.
Definition retimed (s : ScheduleSlot) (n : N) : Slots :=
  let at_ q := if decide (q = s) then n else slot_ticks (slot_lengths production) q in
  {| ticks_a := at_ SlotA; ticks_serve_a := at_ ServeA; ticks_b := at_ SlotB; ticks_serve_b := at_ ServeB |}.
Definition regrant (x : Client) (k : ReadKey) (g : Grant) : GrantTable :=
  tabulate (fun y j => if decide (y = x /\ j = k) then Some g else granted_pair (candidate_grants production) y j).
Definition recoded (x : Client) (code : ByteString) (entry : N) : ClientProgram :=
  {| program_code := code; program_data := program_data (example_programs x); program_entry := entry |}.
(* A asks for the store. *)
Definition snooping (r : Role) (op : AccessKind) (p : Part) : bool :=
  authorised r op (object_of p) || bool_decide (r = RoleA /\ op = ReadOp /\ p = StorePart).

(* Which clause of Checked refuses which candidate. All others hold. *)
Theorem clause_refusals :
  let S := subjects production in let R := routes production in let A := requested_access production in
  let L := example_layout in let B := slot_lengths production in let G := example_programs in
  let t := candidate_grants production in
  let code x := program_code (G x) in let entry x := program_entry (G x) in
  let with_a program := per_client program (G ClientB) in let with_b program := per_client (G ClientA) program in
  map (clauses example_profile) [
    candidate_with 1 S R A L B G t;
    candidate_with 1 [0; 1; 2; 3] R A L B G t;
    candidate_with 1 S [(0, 2); (1, 2); (0, 1)] A L B G t;
    candidate_with 1 S R snooping L B G t;
    candidate_with 2 S R A L B G t;
    candidate_with 1 S R A L (retimed SlotA 63) G t;
    candidate_with 1 S R A L (retimed ServeB 24) G t;
    candidate_with 1 S R A L (retimed SlotB 65) G t;
    candidate_with 1 S R A (resized Text 4097) B G t;
    candidate_with 1 S R A (resized Stack 4095) B G t;
    candidate_with 1 S R A (resized (DataPart RoleS) 4) B G t;
    candidate_with 1 S R A L B (with_a (recoded ClientA (code ClientA ++ [number_byte 0]) (entry ClientA))) t;
    candidate_with 1 S R A L B (with_b (recoded ClientB (code ClientB) (entry ClientB + 4))) t;
    candidate_with 1 S R A L B (with_b (recoded ClientB (map number_byte [0x6f; 0; 0]) (entry ClientB))) t;
    candidate_with 1 S R A L B G (regrant ClientB Key2 (256, 2))] = [
    [true; true; true; true; true; true];
    [false; true; true; true; true; true];
    [false; true; true; true; true; true];
    [false; true; true; true; true; true];
    [true; false; true; true; true; true];
    [true; true; false; true; true; true];
    [true; true; false; true; true; true];
    [true; true; false; true; true; true];
    [true; true; true; false; true; true];
    [true; true; true; false; true; true];
    [true; true; true; false; true; true];
    [true; true; true; true; false; true];
    [true; true; true; true; false; true];
    [true; true; true; true; false; true];
    [true; true; true; true; true; false]].
Proof. vm_compute. reflexivity. Qed.
Definition idle_costs : Costs :=
  {| hardware := hardware example_costs; software := software example_costs;
     demand := {| opening_demand := 7; admission_demand := 7; user_demand := 0; service_demand := 25;
                  transition_demand := 12; guard_demand := 76 |} |}.
Theorem idle_refused : ~ BudgetOK idle_costs (slot_lengths production).
Proof. refuted. Qed.

Theorem production_valid : Valid example_profile example_policy production.
Proof. exact (conj matched_checked (conj eq_refl (conj eq_refl eq_refl))). Qed.
Definition policy_with a2 store data : Policy :=
  {| approve_a0 := true; approve_a2 := a2; approve_b0 := true; policy_store := store; policy_data := data |}.
Theorem valid_refused :
  let D := policy_store example_policy in let data := policy_data example_policy in
  ~ Valid example_profile (policy_with false D data) production /\
  ~ Valid example_profile (policy_with true
    (per_client (store_row None (cell1 (D ClientA)) (cell2 (D ClientA))) (D ClientB)) data) production /\
  ~ Valid example_profile (policy_with true D (per_client [] [])) production /\
  forall P, ~ Valid example_profile P (regranted production (regrant ClientB Key2 (1, 2))).
Proof.
  split; [|split; [|split]].
  - intros [_ [G _]]. discriminate G.
  - intros [_ [_ [D _]]]. discriminate D.
  - intros [_ [_ [_ D]]]. discriminate D.
  - intros P [_ [G _]]. apply (f_equal (fun u => granted_pair u ClientB Key2)) in G. destruct P. discriminate G.
Qed.

(* The obligations hold for the example profile, and each can fail. *)
Definition with_bytes (T : Profile) text service grant : Profile :=
  {| profile_revision := profile_revision T; costs := costs T; kernel_footprint := kernel_footprint T;
     boot_bytes := boot_bytes T; text_bytes := text; fixed_bytes := fixed_bytes T; service_bytes := service;
     manifest_bytes := manifest_bytes T; store_bytes := store_bytes T; grant_bytes := grant |}.
Definition with_costs (T : Profile) (c : Costs) : Profile :=
  {| profile_revision := profile_revision T; costs := c; kernel_footprint := kernel_footprint T;
     boot_bytes := boot_bytes T; text_bytes := text_bytes T; fixed_bytes := fixed_bytes T;
     service_bytes := service_bytes T; manifest_bytes := manifest_bytes T; store_bytes := store_bytes T;
     grant_bytes := grant_bytes T |}.
Lemma grant_length g : length (example_grant g) = 3%nat.
Proof. destruct g as [[]|]; reflexivity. Qed.
Lemma grants_length g : length (example_grants g) = 6%nat.
Proof. unfold example_grants. rewrite length_app, !grant_length. reflexivity. Qed.
Lemma value_length v : length (example_value v) = 5%nat.
Proof. destruct v; reflexivity. Qed.
Lemma row_length r : length (example_row r) = 15%nat.
Proof. unfold example_row. rewrite !length_app, !value_length. reflexivity. Qed.
Theorem example_sized : Sized example_profile.
Proof.
  intros v C _ p Own. destruct p as [| | | | | | | | |[]|[]]; try (apply N.leb_le; destruct v as [[]|]; reflexivity).
  - unfold own_content. cbn [content store_bytes example_profile]. rewrite length_app, !row_length.
    apply N.leb_le. reflexivity.
  - unfold own_content. cbn [content grant_bytes example_profile]. rewrite length_app, !grants_length.
    apply N.leb_le. reflexivity.
  - destruct (proj1 (Own ClientA) eq_refl).
  - destruct (proj1 (Own ClientB) eq_refl).
  - destruct (proj2 (Own ClientA) eq_refl).
  - destruct (proj2 (Own ClientB) eq_refl).
Qed.
Theorem sized_fails : ~ Sized (with_bytes example_profile (fun _ => List.repeat (number_byte 0) 65)
  (service_bytes example_profile) (grant_bytes example_profile)).
Proof.
  intros S. assert (H := S None production matched_checked Text). vm_compute in H.
  apply H; [intros []; split; discriminate | reflexivity].
Qed.
Lemma number_byte_injective m n : m < 256 -> n < 256 -> number_byte m = number_byte n -> m = n.
Proof.
  intros M N E. apply (f_equal bv_unsigned) in E. unfold number_byte in E. rewrite !Z_to_bv_unsigned in E.
  unfold bv_wrap in E. change (bv_modulus 8) with 256%Z in E. rewrite !Z.mod_small in E by lia. lia.
Qed.
Theorem grant_injective g g' : match g with Some n => fst n < 256 /\ snd n < 256 | None => True end ->
  match g' with Some n => fst n < 256 /\ snd n < 256 | None => True end -> example_grant g = example_grant g' -> g = g'.
Proof.
  intros W W' E. destruct g as [[a b]|], g' as [[a' b']|]; [| discriminate E | discriminate E | reflexivity].
  destruct W as [Wa Wb], W' as [Wa' Wb'].
  pose proof (f_equal (fun l => nth 1 l (number_byte 0)) E) as A.
  pose proof (f_equal (fun l => nth 2 l (number_byte 0)) E) as B.
  apply number_byte_injective in A, B; try assumption. subst. reflexivity.
Qed.
Theorem value_injective v v' : example_value v = example_value v' -> v = v'.
Proof.
  intros E. destruct v as [w|], v' as [w'|]; [| discriminate E | discriminate E | reflexivity].
  f_equal. apply bv_eq. pose proof (fun n => f_equal (fun l => bv_unsigned (nth n l (number_byte 0))) E) as F.
  pose proof (F 1%nat) as A. pose proof (F 2%nat) as B. pose proof (F 3%nat) as C. pose proof (F 4%nat) as D. clear E F.
  cbn [nth example_value map] in A, B, C, D. rewrite !Z_to_bv_unsigned in A, B, C, D. unfold bv_wrap in *.
  change (bv_modulus 8) with 256%Z in *.
  pose proof (bv_unsigned_in_range _ w) as W. pose proof (bv_unsigned_in_range _ w') as W'.
  change (bv_modulus 32) with 4294967296%Z in *. Z.div_mod_to_equations. lia.
Qed.
Lemma padded_equal l l' : length l = length l' -> (forall j, pad l j = pad l' j) -> l = l'.
Proof.
  intros L E. apply (nth_ext _ _ (Z_to_bv 8 0) (Z_to_bv 8 0) L). intros n _. specialize (E (N.of_nat n)).
  unfold pad in E. rewrite Nat2N.id in E. exact E.
Qed.
Theorem example_faithful : Faithful example_profile.
Proof.
  assert (Rows : forall r r', example_row r = example_row r' -> r = r').
  { intros [a b c] [a' b' c'] E. unfold example_row in E. cbn [cell0 cell1 cell2] in E.
    apply app_inj_1 in E as [A E]; [| rewrite !value_length; reflexivity].
    apply app_inj_1 in E as [B C]; [| rewrite !value_length; reflexivity].
    apply value_injective in A, B, C. subst. reflexivity. }
  split.
  - intros [a b] [a' b'] E. apply padded_equal in E; cbn [store_bytes example_profile of_client for_A for_B] in *;
      [| rewrite !length_app, !row_length; reflexivity].
    apply app_inj_1 in E as [A B]; [| rewrite !row_length; reflexivity]. apply Rows in A, B. subst. reflexivity.
  - intros [[a c] [b d]] [[a' c'] [b' d']] W W' E.
    apply padded_equal in E; cbn [grant_bytes example_profile of_client for_A for_B] in *;
      [| rewrite !length_app, !grants_length; reflexivity].
    apply app_inj_1 in E as [A B]; [| rewrite !grants_length; reflexivity].
    unfold example_grants in A, B. cbn [grant0 grant2] in A, B.
    apply app_inj_1 in A as [A C]; [| rewrite !grant_length; reflexivity].
    apply app_inj_1 in B as [B D]; [| rewrite !grant_length; reflexivity].
    apply grant_injective in A; [| exact (W ClientA Key0) | exact (W' ClientA Key0)].
    apply grant_injective in C; [| exact (W ClientA Key2) | exact (W' ClientA Key2)].
    apply grant_injective in B; [| exact (W ClientB Key0) | exact (W' ClientB Key0)].
    apply grant_injective in D; [| exact (W ClientB Key2) | exact (W' ClientB Key2)].
    subst. reflexivity.
Qed.
Theorem faithful_fails :
  ~ Faithful (with_bytes example_profile (text_bytes example_profile) (service_bytes example_profile) (fun _ => [])).
Proof.
  intros [_ F].
  discriminate (F (policy_table example_policy) (tabulate (fun _ _ => None)) (table_formed example_policy)
    ltac:(intros [] []; exact I) (fun _ => eq_refl)).
Qed.
Theorem example_distinct : Distinct example_profile.
Proof. intros L case _. exists 0. destruct case; vm_compute; discriminate. Qed.
Theorem distinct_fails :
  ~ Distinct (with_bytes example_profile (text_bytes example_profile)
    (fun v L => match v with Some ExpiryFault => [number_byte 3] | _ => service_bytes example_profile v L end)
    (grant_bytes example_profile)).
Proof.
  intros D. destruct (D example_layout ExpiryFault (proj1 (proj2 (proj2 (proj2 matched_checked))))) as [j N].
  exact (N eq_refl).
Qed.
Theorem example_priced : Priced example_costs.
Proof. vm_compute. repeat split; discriminate. Qed.
Theorem priced_fails : ~ Priced
  {| hardware := hardware example_costs; software := software example_costs;
     demand := {| opening_demand := 7; admission_demand := 7; user_demand := 10; service_demand := 0;
                  transition_demand := 12; guard_demand := 76 |} |}.
Proof. intros [_ [_ [S _]]]. vm_compute in S. exact (S eq_refl). Qed.
Definition example_deployment : Deployment := deployed example_policy production.
Theorem example_supported : Supported example_profile example_deployment.
Proof. split; [decided | split; [decided | split; [decided | reflexivity]]]. Qed.
Definition deployment_with (P : Policy) (b : Slots) : Deployment :=
  {| deployed_policy := P; deployed_layout := example_layout; deployed_phase := SlotA; deployed_slots := b;
     deployed_programs := example_programs |}.
Theorem supported_fails :
  ~ Supported example_profile (deployment_with example_policy (retimed SlotA 63)) /\
  ~ Supported example_profile
    (deployment_with (policy_with true (policy_store example_policy) (per_client [] [])) (slot_lengths production)).
Proof.
  split; intros [_ [_ [B D]]]; [| discriminate D]. revert B. refuted.
Qed.
Theorem example_nonempty : Nonempty example_profile.
Proof. exists example_deployment. exact example_supported. Qed.
(* Without user work no deployment is supported at all. *)
Theorem nonempty_fails : ~ Nonempty (with_costs example_profile idle_costs).
Proof. intros [d [_ [_ [[U _] _]]]]. discriminate U. Qed.
Theorem example_ids : EnoughIds (fun _ => 2) (fun _ => 2) /\ EnoughIds (fun _ => 2) (fun _ => 1) /\
  ~ EnoughIds (fun _ => 1) (fun _ => 1) /\ ~ EnoughIds (fun _ => 2) (fun _ => 3).
Proof.
  split; [| split; [| split]]; [intros x; split; reflexivity || discriminate.. | |];
    intros H; destruct (H ClientA) as [A B]; lia.
Qed.

(* Change one byte of an image or of RAM. *)
Definition poke (I : Image) (a : N) (b : option (bv 8)) : Image :=
  {| image_byte := fun x => if x =? a then b else image_byte I x; image_page := image_page I |}.
Definition scribble (s : HandoffState) (a : N) (b : bv 8) : HandoffState :=
  {| regs := regs s; board := board s; memory := fun x => if (x =? Z.of_N a)%Z then b else memory s x |}.
Theorem linked_fails T P C I a b : Linked T P C I -> b <> image_byte I a -> ~ Linked T P C (poke I a b).
Proof.
  intros K N K'. pose proof (one_image T P C _ _ a K K') as E. cbn in E. rewrite N.eqb_refl in E. exact (N (eq_sym E)).
Qed.
Definition example_image : Image := snd (build_for example_profile example_deployment).
Theorem image_accepted r :
  Accepted example_profile example_policy production example_image (handoff_of r example_image).
Proof. exact (proj2 (buildable example_profile r example_sized example_deployment example_supported)). Qed.
(* One byte of kernel text, one of zero fill and one in a guard. *)
Theorem linked_bytes :
  Forall (fun '(a, b) => ~ Linked example_profile example_policy production (poke example_image a b))
  [(part_start example_layout Text, Some (number_byte 0));
   (part_start example_layout KernelState + 4095, Some (number_byte 1));
   (part_start example_layout Boot + 4096, Some (number_byte 0))].
Proof.
  repeat constructor; (apply linked_fails; [exact (proj1 (proj2 (image_accepted init_regstate))) |]);
    vm_compute; discriminate.
Qed.
(* The image does not hold what this policy approves, although it agrees with its manifest. *)
Theorem linked_data : ~ Linked example_profile (policy_with true (policy_store example_policy) (per_client [] []))
  production example_image.
Proof.
  intros K. pose proof (same_content _ _ _ _ (DataPart RoleA) 0 K (proj1 (proj2 (image_accepted init_regstate)))) as E.
  vm_compute in E. discriminate E.
Qed.
Theorem builder_fails r : ~ Buildable example_profile
  (fun d => let (C, I) := build_for example_profile d in
     (C, poke I (part_start example_layout Text) (Some (number_byte 0))))
  (handoff_of r).
Proof.
  intros B. destruct (B example_deployment example_supported) as [_ [_ [K _]]].
  exact (Forall_inv linked_bytes K).
Qed.
Definition with_word (reg : register) (w : type_of_register reg) (s : HandoffState) : HandoffState :=
  {| regs := register_set reg w (regs s); board := board s; memory := memory s |}.
Lemma read_word reg w s : register_lookup reg (regs (with_word reg w s)) = w.
Proof. apply register_lookup_set. Qed.
Theorem entry_fails r : let s := handoff_of r example_image in
  ~ Entry example_image (scribble s (part_start example_layout Text) (number_byte 0)) /\
  ~ Entry example_image (with_word mie (Z_to_bv 64 0x80) s).
Proof.
  split.
  - intros [_ H]. specialize (H (part_start example_layout Text) (number_byte 0x73) ltac:(vm_compute; reflexivity)).
    unfold byte_at in H. cbn [scribble memory] in H. rewrite Z.eqb_refl in H. discriminate H.
  - generalize (handoff_of r example_image). intros s [[_ [_ [_ [_ [[H _] _]]]]] _]. rewrite read_word in H.
    apply (f_equal bv_unsigned) in H. vm_compute in H. discriminate H.
Qed.
Theorem envelope_fails r : let s := handoff_of r example_image in ~ Envelope example_image
  {| regs := regs s; memory := memory s;
     board := {| harts := 1; has_isa := true; can_fetch := false; can_read_scratch := true; can_write_scratch := true;
                 can_write_stack := true; pmp_count := 16; pmp_granularity := 4; plic_enable := plic_enable (board s);
                 plic_threshold := plic_threshold (board s) |} |}.
Proof. intros s [H _]. discriminate H. Qed.
(* A service byte of no variant leaves nothing Structural. *)
Theorem structural_fails v s : ~ Structural example_profile v production
  (poke example_image (part_start example_layout (CodePart RoleS)) (Some (number_byte 9))) s.
Proof.
  intros [_ [[H _] _]]. destruct (H (CodePart RoleS)) as [_ B]. specialize (B 0 eq_refl).
  destruct v as [[]|]; vm_compute in B; discriminate B.
Qed.
Theorem example_diagnostic r :
  exists I, Diagnostic example_profile Case6 example_policy (mismatched Case6) I (handoff_of r I).
Proof. exact (proj1 (proj2 (branches _ _ _ r example_sized production_valid)) Case6). Qed.
(* No change, and both changes at once. *)
Theorem diagnostic_fails case I s :
  ~ Diagnostic example_profile case example_policy production I s /\
  ~ Diagnostic example_profile case example_policy
    (regranted production (with_mismatch Case6 (with_mismatch Case7 (policy_table example_policy)))) I s.
Proof. split; intros [_ [G _]]; destruct case; discriminate G. Qed.
(* The production image, and a manifest that no policy approves. *)
Theorem fault_fails case I s :
  ~ FaultFixture example_profile case production example_image s /\
  ~ FaultFixture example_profile case (mismatched Case6) I s.
Proof.
  split; intros H.
  - exact (fault_refused _ _ example_policy _ _ _ example_distinct H (proj1 (proj2 (image_accepted init_regstate)))).
  - destruct H as [[P [_ [G _]]] _]. exact (mismatch_not_approved Case6 (policy_table example_policy) P G).
Qed.
(* G(A) here is cells 0 and 2 of A. The stores differ in all four others. *)
Definition other_store : KeyStore :=
  let D := policy_store example_policy in let v := Some (Z_to_bv 32 99) in
  per_client (store_row (cell0 (D ClientA)) None (cell2 (D ClientA))) (store_row v v v).
Theorem example_alike : let D := policy_store example_policy in let t := policy_table example_policy in
  Alike t ClientA D other_store /\ ~ Alike t ClientB D other_store /\
  (forall j, stored_value D ClientB j <> stored_value other_store ClientB j) /\
  stored_value D ClientA Cell1 <> stored_value other_store ClientA Cell1.
Proof.
  split; [intros [] _; reflexivity |]. split; [intros H; discriminate (H Key0 eq_refl) |].
  split; [intros []; discriminate | discriminate].
Qed.
Theorem alike_empty x D D' : Alike (tabulate (fun _ _ => None)) x D D'.
Proof. intros k H. destruct x, k; discriminate H. Qed.
(* The mismatched grant of case 6 takes A's cell 0 out of G(A). *)
Theorem mismatch_unseen : ~ Granted (candidate_grants (mismatched Case6)) ClientA Key0.
Proof. discriminate. Qed.

(* Runs. A step of the toy machine advances the PC and takes cost ticks. *)
Definition beat (cost : N) : TimedEvent := Took InstructionStep cost.
Theorem steady run : (forall e, In e run -> e = beat 1) -> Env (hardware example_costs) run.
Proof.
  intros H. split.
  - intros e E. rewrite (H e E). discriminate.
  - intros before span after -> L. destruct span as [|e span]; [exact L |].
    rewrite (H e) by (apply in_or_app; right; left; reflexivity). cbn. lia.
Qed.
Theorem beats n : Env (hardware example_costs) (List.repeat (beat 1) n).
Proof. apply steady. intros e E. exact (repeat_spec _ _ _ E). Qed.
Theorem env_fails : let h := hardware example_costs in
  ~ Env h [beat 3] /\ ~ Env h [Outside] /\ ~ Env h (List.repeat (beat 0) 2).
Proof.
  split; [|split]; intros [W S].
  - exact (W (beat 3) (or_introl eq_refl) eq_refl).
  - exact (W Outside (or_introl eq_refl)).
  - specialize (S [] (List.repeat (beat 0) 2) [] eq_refl). vm_compute in S. apply S; [discriminate | reflexivity].
Qed.
(* A trap routine of up to n instructions of one tick each. *)
Definition trap_paths (n : nat) (r : Routine) (run : list TimedEvent) : Prop :=
  r = TrapRoutine /\ exists m, (m <= n)%nat /\ run = List.repeat (beat 1) m.
Lemma ticks_steady n : total_ticks (List.repeat (beat 1) n) = N.of_nat n.
Proof.
  induction n as [|n IH]; [reflexivity |].
  change (1 + total_ticks (List.repeat (beat 1) n) = N.of_nat (S n)). rewrite IH. lia.
Qed.
Theorem example_derived : Derived example_costs (trap_paths 3).
Proof. intros r run [-> [m [M ->]]] _. rewrite ticks_steady. cbn. lia. Qed.
Theorem derived_fails : ~ Derived example_costs (trap_paths 4).
Proof.
  intros D. exact (D TrapRoutine (List.repeat (beat 1) 4)
    (conj eq_refl (ex_intro _ 4%nat (conj (le_n 4) eq_refl))) (beats 4) eq_refl).
Qed.
Definition advanced (s : HandoffState) : HandoffState :=
  with_word PC (bv_add (register_lookup PC (regs s)) (Z_to_bv 64 4)) s.
Definition toy (ready : HandoffState -> Prop) (cost : N) : StepRelation :=
  fun s e t => ready s /\ e = beat cost /\ t = advanced s.
Definition anywhere (_ : HandoffState) : Prop := True.
Definition opens_second (_ : ScheduleSlot) (s : HandoffState) : Prop :=
  register_lookup PC (regs s) = Z_to_bv 64 0x80000008.
Definition entry_pc (s : HandoffState) : Prop := register_lookup PC (regs s) = Z_to_bv 64 0x80000000.
Lemma structural_start T v C I s : Structural T v C I s -> entry_pc s.
Proof. intros [_ [_ [[[_ [_ [_ [_ [H _]]]]] _] _]]]. exact H. Qed.
Lemma pc_after s w : register_lookup PC (regs s) = w ->
  register_lookup PC (regs (advanced s)) = bv_add w (Z_to_bv 64 4).
Proof. intros <-. apply read_word. Qed.
Lemma early s : entry_pc s ->
  register_lookup PC (regs (advanced s)) = Z_to_bv 64 0x80000004 /\ opens_second SlotA (advanced (advanced s)) /\
  ~ opens_second SlotA s /\ ~ opens_second SlotA (advanced s).
Proof.
  intros H. assert (H4 := pc_after s _ H). assert (H8 := pc_after _ _ H4). unfold opens_second.
  split; [rewrite H4; apply bv_eq; reflexivity |]. split; [rewrite H8; apply bv_eq; reflexivity |].
  split; [unfold entry_pc in H; rewrite H | rewrite H4]; intros N; apply (f_equal bv_unsigned) in N; vm_compute in N;
    discriminate N.
Qed.
(* Until it opens, the toy boot is at its start, one step in or at the opening. *)
Lemma toy_runs ready s run t :
  TimedRun (fun a e b => ~ opens_second SlotA a /\ toy ready 1 a e b) s run t -> entry_pc s ->
  (run = [] /\ t = s) \/ (run = [beat 1] /\ t = advanced s) \/ (run = [beat 1; beat 1] /\ opens_second SlotA t).
Proof.
  intros R. induction R as [s|s t u run e R IH [Quiet [_ [-> ->]]]]; intros At; [left; split; reflexivity |].
  destruct (IH At) as [[-> ->]|[[-> ->]|[-> Open]]].
  - right. left. split; reflexivity.
  - right. right. split; [reflexivity | exact (proj1 (proj2 (early s At)))].
  - destruct (Quiet Open).
Qed.
(* The target fixes one register of the platform. The boot may run anywhere or need just that register, so ready can be
   anywhere or hart_on itself. *)
Definition hart_on (r : regstate) : Prop := register_lookup hart_state r = HART_ACTIVE tt.
Theorem example_boots (ready : HandoffState -> Prop) : (forall s, hart_on (regs s) -> ready s) ->
  BoundedBoot example_profile hart_on (toy ready 1) opens_second.
Proof.
  intros Enough. split; [exact (beats 0) |]. split.
  { intros v C I s H. exists (on_platform (register_set hart_state (HART_ACTIVE tt) init_regstate) (regs s)).
    split; [destruct (regs s); reflexivity | exact (platform_free _ _ _ _ _ _ H)]. }
  intros v C I s H On run t R _.
  assert (Go : forall n u, hart_on (regs u) -> exists e w,
    toy ready 1 u e w /\ Env (hardware example_costs) (List.repeat (beat 1) n ++ [e])).
  { intros n u On'. exists (beat 1), (advanced u). split; [exact (conj (Enough u On') (conj eq_refl eq_refl)) |].
    apply steady. intros e E. apply in_app_or in E as [E|[E|[]]]; [exact (repeat_spec _ _ _ E) | exact (eq_sym E)]. }
  destruct (toy_runs _ _ _ _ R (structural_start _ _ _ _ _ H)) as [[-> ->]|[[-> ->]|[-> Open]]];
    (split; [discriminate |]).
  - intros _. exact (Go 0%nat s On).
  - intros _. apply (Go 1%nat). unfold hart_on, advanced, with_word. cbn [regs].
    rewrite irrelevant_register_set by reflexivity. exact On.
  - intros N. destruct (N Open).
Qed.
(* Any register state will do to refute a boot, so take the model's initial one. *)
Theorem some_start T C : Sized T -> Checked T C -> exists I s, Structural T None C I s /\ entry_pc s.
Proof.
  intros S K. pose proof (structural_exists T None C init_regstate S K) as H. do 2 eexists.
  split; [exact H | exact (structural_start _ _ _ _ _ H)].
Qed.
(* The boots below fail with every target, because each has to allow some start. *)
Lemma met_start T C target step opens : Sized T -> Checked T C -> BoundedBoot T target step opens ->
  exists I s, Structural T None C I s /\ target (regs s) /\ entry_pc s.
Proof.
  intros S K [_ [B _]]. destruct (some_start T C S K) as [I [s [H _]]]. destruct (B None C I s H) as [r [Met [_ H']]].
  do 2 eexists. split; [exact H' |]. split; [exact Met | exact (structural_start _ _ _ _ _ H')].
Qed.
Definition one_beat s ready cost (R : ready s) (N : ~ opens_second SlotA s) :
  TimedRun (fun a e b => ~ opens_second SlotA a /\ toy ready cost a e b) s [beat cost] (advanced s) :=
  run_next _ s s (advanced s) [] (beat cost) (run_stop _ s) (conj N (conj R (conj eq_refl eq_refl))).
Definition hurried : Profile := with_costs example_profile
  {| hardware := hardware example_costs;
     software := fun r => match r with BootRoutine => 1 | _ => software example_costs r end;
     demand := example_demand |}.
Theorem slow_fails target : ~ BoundedBoot hurried target (toy anywhere 1) opens_second.
Proof.
  intros Boots.
  destruct (met_start hurried production _ _ _ example_sized matched_checked Boots) as [I [s [H [Met At]]]].
  destruct Boots as [_ [_ B]].
  destruct (early s At) as [_ [_ [N1 N2]]].
  pose proof (run_next _ s (advanced s) _ _ (beat 1) (one_beat s anywhere 1 Logic.I N1)
    (conj N2 (conj Logic.I (conj eq_refl eq_refl)))) as R.
  destruct (B None production I s H Met _ _ R (beats 2)) as [T _]. exact (T eq_refl).
Qed.
Definition not_stuck (s : HandoffState) : Prop := register_lookup PC (regs s) <> Z_to_bv 64 0x80000004.
Theorem stuck_fails target : ~ BoundedBoot example_profile target (toy not_stuck 1) opens_second.
Proof.
  intros Boots. destruct (met_start _ production _ _ _ example_sized matched_checked Boots) as [I [s [H [Met At]]]].
  destruct Boots as [_ [_ B]].
  destruct (early s At) as [Pc [_ [N1 N2]]].
  assert (Ready : not_stuck s).
  { unfold not_stuck. rewrite At. intros E. apply (f_equal bv_unsigned) in E. discriminate E. }
  destruct (B None production I s H Met _ _ (one_beat s not_stuck 1 Ready N1) (beats 1)) as [_ More].
  destruct (More N2) as [e [u [[Go _] _]]]. exact (Go Pc).
Qed.
Theorem frozen_fails target : ~ BoundedBoot example_profile target (toy anywhere 0) opens_second.
Proof.
  intros Boots. destruct (met_start _ production _ _ _ example_sized matched_checked Boots) as [I [s [H [Met At]]]].
  destruct Boots as [_ [_ B]].
  destruct (early s At) as [_ [_ [N1 N2]]].
  assert (Still : Env (hardware example_costs) [beat 0]).
  { split; [intros e [<-|[]]; discriminate |]. intros before span after E L. apply (f_equal (@length _)) in E.
    rewrite !length_app in E. cbn in E, L. lia. }
  destruct (B None production I s H Met _ _ (one_beat s anywhere 0 Logic.I N1) Still) as [_ More].
  destruct (More N2) as [e [u [[_ [-> _]] W]]]. exact (proj2 (proj2 (env_fails)) W).
Qed.
(* This boot reads the key of A's first grant and stops unless it is 0. *)
Definition wants_key0 (s : HandoffState) : Prop := byte_at s (part_start example_layout GrantsPart + 2) = number_byte 0.
Theorem picky_fails target : ~ BoundedBoot example_profile target (toy wants_key0 1) opens_second.
Proof.
  intros Boots. destruct (met_start _ _ _ _ _ example_sized mismatched_checked Boots) as [I [s [H [Met At]]]].
  destruct Boots as [_ [_ B]].
  destruct (early s At) as [_ [_ [N1 _]]].
  destruct (B None _ I s H Met [] s (run_stop _ s) (beats 0)) as [_ More]. destruct (More N1) as [e [u [[Go _] _]]].
  destruct H as [_ [[Bytes _] [_ Ram]]]. pose proof (Ram _ _ (proj2 (Bytes GrantsPart) 2 eq_refl)) as Held.
  unfold wants_key0 in Go. cbn [mismatched regranted candidate_layout production] in Held. rewrite Go in Held.
  apply (f_equal bv_unsigned) in Held. vm_compute in Held. discriminate Held.
Qed.
Lemma pending_structural T v C I s : Structural T v C I s -> Structural T v C I (with_word mip (Z_to_bv 64 0x80) s).
Proof.
  destruct s as [r b m]. destruct r. intros [K [H [[E [St [Status [Isa [[Ie [_ Tail]] Rest]]]]] Ram]]].
  exact (conj K (conj H (conj (conj E (conj St (conj Status (conj Isa
    (conj (conj Ie (conj (or_introl eq_refl) Tail)) Rest))))) Ram))).
Qed.
(* A target may not contradict Entry, nor leave out what K0.2 allows, here a pending timer. *)
Theorem target_fails step opens : ~ BoundedBoot example_profile (fun r => register_lookup mie r = Z_to_bv 64 0x80)
  step opens /\ ~ BoundedBoot example_profile (fun r => register_lookup mip r = Z_to_bv 64 0) step opens.
Proof.
  destruct (some_start example_profile production example_sized matched_checked) as [I [s [H _]]]. split.
  - intros [_ [B _]]. destruct (B None production I s H) as [r [E [_ [_ [_ [[_ [_ [_ [_ [[Off _] _]]]]] _]]]]]].
    cbn [regs] in Off. rewrite E in Off. apply (f_equal bv_unsigned) in Off. vm_compute in Off. discriminate Off.
  - intros [_ [B _]]. destruct (B None production I _ (pending_structural _ _ _ _ _ H)) as [r [E [Same _]]].
    destruct (Same (R_bitvector_64 mip)) as [In|Same']; [cbn in In; intuition discriminate |].
    rewrite E in Same'. cbn [with_word regs] in Same'. rewrite register_lookup_set in Same'.
    apply (f_equal bv_unsigned) in Same'. vm_compute in Same'. discriminate Same'.
Qed.
Theorem stall_fails target step opens : ~ BoundedBoot (with_costs example_profile
  {| hardware := {| instruction_cost := 2; access_cost := 3; timer_cost := 1; delivery_cost := 4; pending_delay := 1;
                    stall_bound := 0 |}; software := software example_costs; demand := example_demand |})
  target step opens.
Proof. intros [[_ S] _]. exact (S [] [] [] eq_refl ltac:(discriminate) eq_refl). Qed.

Print Assumptions clause_refusals.
Print Assumptions idle_refused.
Print Assumptions production_valid.
Print Assumptions valid_refused.
Print Assumptions grant_length.
Print Assumptions grants_length.
Print Assumptions value_length.
Print Assumptions row_length.
Print Assumptions example_sized.
Print Assumptions sized_fails.
Print Assumptions number_byte_injective.
Print Assumptions grant_injective.
Print Assumptions value_injective.
Print Assumptions padded_equal.
Print Assumptions example_faithful.
Print Assumptions faithful_fails.
Print Assumptions example_distinct.
Print Assumptions distinct_fails.
Print Assumptions example_priced.
Print Assumptions priced_fails.
Print Assumptions example_supported.
Print Assumptions supported_fails.
Print Assumptions example_nonempty.
Print Assumptions nonempty_fails.
Print Assumptions example_ids.
Print Assumptions linked_fails.
Print Assumptions image_accepted.
Print Assumptions linked_bytes.
Print Assumptions linked_data.
Print Assumptions builder_fails.
Print Assumptions read_word.
Print Assumptions entry_fails.
Print Assumptions envelope_fails.
Print Assumptions structural_fails.
Print Assumptions example_diagnostic.
Print Assumptions diagnostic_fails.
Print Assumptions fault_fails.
Print Assumptions example_alike.
Print Assumptions alike_empty.
Print Assumptions mismatch_unseen.
Print Assumptions steady.
Print Assumptions beats.
Print Assumptions env_fails.
Print Assumptions ticks_steady.
Print Assumptions example_derived.
Print Assumptions derived_fails.
Print Assumptions structural_start.
Print Assumptions pc_after.
Print Assumptions early.
Print Assumptions toy_runs.
Print Assumptions example_boots.
Print Assumptions some_start.
Print Assumptions met_start.
Print Assumptions slow_fails.
Print Assumptions stuck_fails.
Print Assumptions frozen_fails.
Print Assumptions picky_fails.
Print Assumptions pending_structural.
Print Assumptions target_fails.
Print Assumptions stall_fails.
