(* K1.9. The window of a role and what User PMP allows while it is installed. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared Facts.
From K1 Require Import Address Region Disjoint Representable Rights Blocks Encoder Decoder Slots Readback Priority.
Import ListNotations.
Local Open Scope N_scope.

(* A role may have its entries in any order. It may have copies and gaps. *)
Definition window_of (r : Role) (L : Layout) (asked : list Setting) : Prop :=
  (forall x, In x asked -> x = Inactive \/ exists p, x = setting_for r p (place_of L p)) /\
  forall p op, authorised r op (object_of p) = true -> In (setting_for r p (place_of L p)) asked.
Definition within_part (L : Layout) (r : Role) (op : AccessKind) (a n : N) : bool :=
  existsb (fun p => authorised r op (object_of p) && covers_access (place_of L p) a n) all_parts.
Definition may_use (L : Layout) (r : Role) (op : AccessKind) (b : N) : Prop :=
  exists p, authorised r op (object_of p) = true /\ in_part L p b.

(* A placement with one slot per part, the same for all roles. *)
Definition window_parts : list Part :=
  [CodePart RoleA; DataPart RoleA; CodePart RoleB; DataPart RoleB;
   CodePart RoleS; DataPart RoleS; StorePart; GrantsPart].
Definition window_settings (L : Layout) (r : Role) :=
  map (fun p => setting_for r p (place_of L p)) window_parts.
Definition role_entries (L : Layout) (r : Role) : list (Z * Z) :=
  map (fun p => let c := config_for r p in
    (bv_unsigned c, match encode_region (place_of L p) with Some v => bv_unsigned v | None => 0%Z end))
    window_parts.

Definition adjacent_layout : Layout :=
  let page i := extent (ram_base + 4096 * i) 4096 in
  Build_Layout (page 0) (page 1) (page 2) (page 3) (page 4) (page 5) (page 6)
    (extent 0x80016000 32) (extent 0x80016020 32) (page 16) (page 18) (page 20) (page 17) (page 19) (page 21).
Definition adjacent_footprint : KernelFootprint :=
  {| needed_size := fun _ => 32; part_alignment := 32; guard_gap := 0 |}.

Local Open Scope Z_scope.
Theorem window_answers :
  let L := adjacent_layout in
  (map (fun r => let '(c, v) := slot_vectors (role_entries L r) in
     readback_matches (window_settings L r) c v) [RoleA; RoleB; RoleS],
   map (fun '(r, a, n, op) => pmp_answer (pmp_state (role_entries L r)) a n op User)
     [(RoleA, 0x80010000, 4, ExecuteOp); (RoleA, 0x80010000, 1, WriteOp);
      (RoleA, 0x80010ffc, 8, ReadOp); (RoleA, 0x80010ffc, 4, ReadOp); (RoleA, 0x80011000, 4, ReadOp);
      (RoleA, 0x80011ff8, 8, WriteOp); (RoleA, 0x80011000, 4, ExecuteOp); (RoleA, 0x80011ffc, 8, WriteOp);
      (RoleA, 0x80012000, 8, ReadOp); (RoleA, 0x80016000, 8, ReadOp); (RoleA, 0x80016020, 8, ReadOp);
      (RoleB, 0x80012000, 4, ExecuteOp); (RoleB, 0x80013000, 8, WriteOp); (RoleB, 0x80011000, 8, ReadOp);
      (RoleS, 0x80014000, 4, ExecuteOp); (RoleS, 0x80015000, 8, WriteOp); (RoleS, 0x80016000, 8, ReadOp);
      (RoleS, 0x80016000, 8, WriteOp); (RoleS, 0x80016020, 8, ReadOp); (RoleS, 0x8001601c, 8, ReadOp);
      (RoleS, 0x80016020, 8, WriteOp); (RoleS, 0x80000000, 8, ReadOp)]) =
  ([true; true; true],
   [Some true; Some false; Some false; Some true; Some true; Some true; Some false; Some false;
    Some false; Some false; Some false; Some true; Some true; Some false; Some true; Some true;
    Some true; Some false; Some true; Some false; Some false; Some false]).
Proof. vm_compute. reflexivity. Qed.

Theorem adjacent_fit : Fits adjacent_footprint adjacent_layout.
Proof.
  split; [reflexivity |]. split; [intros [| | | | | | | | | [] | []]; repeat split; discriminate |].
  split.
  - intros [| | | | | | | | | [] | []] [| | | | | | | | | [] | []] H;
      first [contradiction H; reflexivity | left; discriminate | right; discriminate].
  - split; [intros []; discriminate |].
    intros [| | | | | | | | | [] | []] H; try discriminate H; repeat split; discriminate.
Qed.

(* The eight slots are for exactly the parts that some role can use. *)
Lemma window_parts_exact p : In p window_parts <-> is_window p = true.
Proof. destruct p as [| | | | | | | | | [] | []]; cbn; intuition discriminate. Qed.

(* Only a window part can carry a right. *)
Lemma authorised_window r op p : authorised r op (object_of p) = true -> is_window p = true.
Proof. destruct p as [| | | | | | | | | [] | []]; try reflexivity; destruct op; discriminate. Qed.

(* A slot keeps the address of its part even when the role has no rights there. *)
Theorem fixed_slots :
  forall f L, Fits f L -> exists v : vec (mword 64) 64, forall r, exists c : vec (mword 8) 64,
    slot_vectors (role_entries L r) = (c, v) /\
    (forall i p, nth_error window_parts i = Some p ->
      vec_access_dec c (Z.of_nat i) = config_for r p /\
      encode_region (place_of L p) = Some (vec_access_dec v (Z.of_nat i))) /\
    (forall i, 8 <= i < 64 -> vec_access_dec c i = Z_to_bv 8 0) /\
    readback_matches (window_settings L r) c v = true /\ window_of r L (window_settings L r).
Proof.
  intros f L F. set (v := snd (slot_vectors (role_entries L RoleA))). exists v.
  intros r. set (c := fst (slot_vectors (role_entries L r))). exists c. split; [reflexivity |].
  assert (P : forall i p, nth_error window_parts i = Some p ->
    vec_access_dec c (Z.of_nat i) = config_for r p /\
    encode_region (place_of L p) = Some (vec_access_dec v (Z.of_nat i))).
  { intros i p I.
    assert (E : vec_access_dec c (Z.of_nat i) = Z_to_bv 8 (bv_unsigned (config_for r p)) /\
      vec_access_dec v (Z.of_nat i) =
        Z_to_bv 64 (match encode_region (place_of L p) with Some x => bv_unsigned x | None => 0 end)).
    { do 8 (destruct i as [| i]; [injection I as <-; split; reflexivity |]). destruct i; discriminate. }
    destruct E as [-> ->]. rewrite Z_to_bv_bv_unsigned. split; [reflexivity |].
    pose proof (window_representable f L p F (proj1 (window_parts_exact p) (nth_error_In _ _ I))) as R.
    unfold encode_region. rewrite R, Z_to_bv_bv_unsigned. reflexivity. }
  (* The vector lists the highest slot first. Its first 56 bytes are zero. *)
  assert (Z : forall i, 8 <= i < 64 -> vec_access_dec c i = Z_to_bv 8 0).
  { intros i I. unfold vec_access_dec, access_list_dec, access_list_inc.
    change (length_list (projT1 c)) with 64. rewrite (proj2 (Z.ltb_ge (64 - 1 - i) 0) ltac:(lia)).
    pose proof (nth_firstn 56 (projT1 c) (Z.to_nat (64 - 1 - i)) dummy_value) as H.
    rewrite (proj2 (Nat.ltb_lt (Z.to_nat (64 - 1 - i)) 56) ltac:(lia)) in H. rewrite <- H.
    change (firstn 56 (projT1 c)) with (List.repeat (Z_to_bv 8 0) 56).
    erewrite nth_indep by (change (length _) with 56%nat; lia). apply nth_repeat. }
  split; [exact P |]. split; [exact Z |]. split.
  - apply readback_exact. split; [discriminate |]. change sys_pmp_count with 16. intros i I.
    unfold asked_at. destruct (nth_error window_parts (Z.to_nat i)) as [p |] eqn:N.
    + specialize (P _ _ N). rewrite Z2Nat.id in P by lia. destruct P as [-> E].
      unfold window_settings. erewrite nth_error_nth by (rewrite nth_error_map, N; reflexivity).
      apply decode_exact.
      destruct (written_decoded r p _ _ (Z_to_bv 8 0) (Z_to_bv 64 0) eq_refl E) as (x & C & D).
      rewrite legal_stored in C by (reflexivity || (apply legal_needed; eauto)). injection C as <-.
      apply encode_exact in E as (_ & K & _). rewrite K in D. exact D.
    + apply nth_error_None in N. change (length window_parts) with 8%nat in N.
      rewrite nth_overflow, Z by (try change (length (window_settings L r)) with 8%nat; lia).
      repeat split; reflexivity.
  - split.
    + intros x (p & <- & _)%in_map_iff. right. eauto.
    + intros p op A. apply in_map_iff. exists p. split; [reflexivity |].
      apply window_parts_exact. exact (authorised_window r op p A).
Qed.

(* If one part covers the access, any entry sharing a byte must be for that same part. *)
Lemma role_decision f L r asked op a n : Fits f L -> window_of r L asked -> (0 < n)%N ->
  list_allows asked false op a n = within_part L r op a n.
Proof.
  intros F [S A] N.
  set (hits := fun x => match x with
    | Inactive => false | Opens e _ _ _ => share_byte e (extent a n) end).
  assert (H : within_part L r op a n = true -> existsb hits asked = true).
  { intros (q & _ & [R B]%andb_true_iff)%existsb_exists. apply existsb_exists.
    eexists. split; [exact (A q op R) |]. unfold setting_for. cbv zeta.
    assert (T : authorised r ReadOp (object_of q) || authorised r WriteOp (object_of q) ||
      authorised r ExecuteOp (object_of q) = true) by (destruct op; rewrite R; now rewrite ?orb_true_r).
    rewrite covers_bytes in B by exact N. rewrite T. apply share_exact. exists (a + 0)%N. split; [apply B, N |].
    change (a <= a + 0 < a + n)%N. lia. }
  clear A. induction asked as [| [| e rd wr ex] xs IH]; cbn [list_allows existsb hits orb] in *.
  - symmetry. apply not_true_is_false. intros B. discriminate (H B).
  - apply IH; [intros x I; apply S; right; exact I | exact H].
  - destruct (share_byte e (extent a n)) eqn:B.
    2: { apply IH; [intros x I; apply S; right; exact I | exact H]. }
    destruct (S _ (or_introl eq_refl)) as [E | [p E]]; [discriminate |].
    unfold setting_for in E. cbv zeta in E. destruct (_ || _) in E; [| discriminate]. injection E as -> -> -> ->.
    apply eq_true_iff_eq. unfold within_part. rewrite andb_true_iff, existsb_exists.
    replace (match op with ReadOp => _ | WriteOp => _ | ExecuteOp => _ end)
      with (authorised r op (object_of p)) by (destruct op; reflexivity).
    split.
    + intros [C R]. exists p. split; [apply every_part | rewrite R, C; reflexivity].
    + intros (q & _ & [R C]%andb_true_iff). apply share_exact in B as (b & P & I).
      change (a <= b < a + n)%N in I.
      assert (Q : in_part L q b).
      { rewrite covers_bytes in C by exact N. replace b with (a + (b - a))%N by lia. apply C. lia. }
      rewrite (parts_apart f L p q b F P Q). auto.
Qed.

(* User PMP allows exactly the accesses covered by one part with the requested right. *)
Theorem window_exact :
  forall f L r asked s p width op, Fits f L -> window_of r L asked -> reads_as s asked -> 1 <= width <= 4096 ->
    result_in s (pmpCheck p width (access_of op) User) =
      Some (inl (if within_part L r op (address_value p) (Z.to_N width) then None else Some (fault_for op))).
Proof.
  intros f L r asked s p width op F W R N. rewrite (priority_exact asked s p width op User R N).
  change (generic_eq User Machine) with false.
  rewrite (role_decision f L r asked op _ (Z.to_N width) F W ltac:(lia)). reflexivity.
Qed.

(* Each byte of an allowed access is authorised. *)
Theorem window_bytes :
  forall f L r asked s p width op, Fits f L -> window_of r L asked -> reads_as s asked -> 1 <= width <= 4096 ->
    result_in s (pmpCheck p width (access_of op) User) = Some (inl None) ->
    forall j, (j < Z.to_N width)%N -> may_use L r op (address_value p + j).
Proof.
  intros f L r asked s p width op F W R N. rewrite (window_exact f L r asked s p width op F W R N).
  destruct (within_part _ _ _ _ _) eqn:B; [| discriminate].
  apply existsb_exists in B as (q & _ & [A C]%andb_true_iff).
  rewrite covers_bytes in C by lia. intros _ j J. exists q. split; [exact A | apply C, J].
Qed.

(* For widths 1, 2, 4 and 8 the part containing the first byte ends on a multiple of the width. *)
Theorem aligned_bytes :
  forall f L r asked s p width op, Fits f L -> window_of r L asked -> reads_as s asked ->
    In width [1; 2; 4; 8] -> (address_value p mod Z.to_N width = 0)%N ->
    (forall j, (j < Z.to_N width)%N -> may_use L r op (address_value p + j)) ->
    result_in s (pmpCheck p width (access_of op) User) = Some (inl None).
Proof.
  intros f L r asked s p width op F W R I A B.
  assert (T : 1 <= width <= 4096) by (cbn [In] in I; lia).
  assert (D : (Z.to_N width | 8)%N).
  { apply N.Lcm0.mod_divide. destruct I as [<- | [<- | [<- | [<- | []]]]]; reflexivity. }
  rewrite (window_exact f L r asked s p width op F W R T).
  enough (G : within_part L r op (address_value p) (Z.to_N width) = true) by (rewrite G; reflexivity).
  destruct (B 0%N ltac:(lia)) as (q & H & P). rewrite N.add_0_r in P.
  apply existsb_exists. exists q. split; [apply every_part | rewrite H; cbn [andb]].
  destruct (region_block _ (window_representable f L q F (authorised_window _ _ _ H))) as (u & k & E).
  assert (M : (Z.to_N width | extent_end (place_of L q))%N).
  { rewrite E. unfold extent_end, napot_block. cbn [extent_start extent_size].
    rewrite N.pow_add_r. apply N.divide_add_r; [apply N.divide_mul_r |]; apply N.divide_mul_r; exact D. }
  unfold covers_access. rewrite andb_true_iff, !N.leb_le.
  change (extent_start (place_of L q) <= address_value p < extent_end (place_of L q))%N in P.
  apply N.Lcm0.mod_divide in A. pose proof (N.divide_sub_r _ _ _ M A) as S. apply N.divide_pos_le in S; lia.
Qed.

Print Assumptions window_answers.
Print Assumptions adjacent_fit.
Print Assumptions window_parts_exact.
Print Assumptions authorised_window.
Print Assumptions fixed_slots.
Print Assumptions role_decision.
Print Assumptions window_exact.
Print Assumptions window_bytes.
Print Assumptions aligned_bytes.
