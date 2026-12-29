(* K1.3. Do two ranges share a physical byte? *)
From Stdlib Require Import NArith List Lia.
From stdpp Require Import base.
From K11 Require Import Shared Sample.
From K1 Require Import Address Region.
Import ListNotations.
Local Open Scope N_scope.

(* How a board decodes addresses. Each mirror sends the addresses of one range to other ones, once each and in the order
   of the list. Without a mirror every address reaches the byte of its own number. *)
Record Mirror := mirror { mirror_at : Extent; mirror_of : N }.
Definition redirect (r : Mirror) (a : N) : N :=
  let s := extent_start (mirror_at r) in
  if (s <=? a) && (a <? extent_end (mirror_at r)) then mirror_of r + (a - s) else a.
Definition byte_reached (m : list Mirror) (a : N) : N := fold_left (fun b r => redirect r b) m a.

(* The bytes that a range reaches through one mirror, from below it, in it and above it. Some of these can be empty. *)
Definition from_to (s e : N) : Extent := extent s (e - s).
Definition split_at (r : Mirror) (x : Extent) : list Extent :=
  let s := extent_start (mirror_at r) in
  let e := extent_end (mirror_at r) in
  let first := N.max (extent_start x) s in
  [from_to (extent_start x) (N.min (extent_end x) s);
   extent (mirror_of r + (first - s)) (N.min (extent_end x) e - first);
   from_to (N.max (extent_start x) e) (extent_end x)].
Definition ranges_reached (m : list Mirror) (x : Extent) : list Extent :=
  fold_left (fun l r => flat_map (split_at r) l) m [x].
Definition share_byte (x y : Extent) : bool :=
  N.max (extent_start x) (extent_start y) <? N.min (extent_end x) (extent_end y).
Definition disjoint_regions (m : list Mirror) (x y : Extent) : bool :=
  forallb (fun u => forallb (fun v => negb (share_byte u v)) (ranges_reached m y)) (ranges_reached m x).

(* K0.2's physical map: all that a layout may not use, up to the end of the address space. *)
Definition ram_end : N := 0x88000000.
Definition reserved_ranges : list Extent := [from_to 0 ram_base; from_to fdt ram_end; from_to ram_end address_space].

(* A device that answers the next eight addresses too, and a board that shows its RAM again at 4 GiB. *)
Definition sample_device : Extent := extent 0x10000000 8.
Definition device_double : Extent := extent 0x10000008 8.
Definition device_twice : list Mirror := [mirror device_double (extent_start sample_device)].
Definition ram_twice : list Mirror := [mirror (extent 0x100000000 0x8000000) ram_base].
Definition ram_page (n : N) : Extent := extent (ram_base + 4096 * n) 4096.
(* The nine cases of the specification: five times disjoint, then an overlap of one byte, a range in the unused end of
   a page, a device's double and the device, and RAM twice. The three controls of K1.3 have to fail here. *)
Theorem disjoint_answers :
  map (fun '(m, x, y) => disjoint_regions m x y)
    [([], ram_page 0, ram_page 2);
     ([], ram_page 0, ram_page 1);
     ([], from_to (fdt - 4096) fdt, from_to fdt ram_end);
     ([], sample_device, device_double);
     (device_twice, ram_page 0, from_to 0 ram_base);
     ([], ram_page 0, extent (ram_base + 4095) 4096);
     ([], ram_page 0, extent (ram_base + 4088) 8);
     (device_twice, device_double, sample_device);
     (ram_twice, ram_page 0, from_to ram_end address_space)] =
  [true; true; true; true; true; false; false; false; false].
Proof. vm_compute. reflexivity. Qed.

Lemma share_exact x y : share_byte x y = true <-> exists a, in_extent x a /\ in_extent y a.
Proof.
  unfold share_byte, extent_end, in_extent. rewrite N.ltb_lt. split; [intros H | intros [a A]; lia].
  exists (N.max (extent_start x) (extent_start y)). lia.
Qed.
Lemma split_exact r x c :
  (exists a, in_extent x a /\ redirect r a = c) <-> exists u, In u (split_at r x) /\ in_extent u c.
Proof.
  destruct r as [[s n] t], x as [b k]. unfold redirect, split_at, from_to, extent_end, in_extent. cbn. split.
  - intros [a [A <-]]. destruct (N.leb_spec s a), (N.ltb_spec a (s + n)); cbn [andb]; [| | | lia];
      eexists; (split; [| shelve]); [right; left | right; right; left | left]; reflexivity.
    Unshelve. all: cbn; lia.
  - intros [u [[<- | [<- | [<- | []]]] C]]; cbn in C; [exists c | exists (s + (c - t)) | exists c]; (split; [lia |]);
      destruct (N.leb_spec s c), (N.leb_spec s (s + (c - t))), (N.ltb_spec c (s + n)),
        (N.ltb_spec (s + (c - t)) (s + n)); cbn [andb]; lia.
Qed.
Lemma ranges_exact m x c :
  (exists a, in_extent x a /\ byte_reached m a = c) <-> exists u, In u (ranges_reached m x) /\ in_extent u c.
Proof.
  unfold ranges_reached.
  enough (G : forall l, (exists a, (exists u, In u l /\ in_extent u a) /\ byte_reached m a = c) <->
    exists u, In u (fold_left (fun l r => flat_map (split_at r) l) m l) /\ in_extent u c).
  { rewrite <- G. split; intros [a [A E]]; exists a; (split; [| exact E]).
    - exists x. split; [left; reflexivity | exact A].
    - destruct A as [u [[<- | []] A]]. exact A. }
  induction m as [| r m IH]; intros l; cbn.
  - split; [intros [a [A <-]]; exact A | intros A; exists c; split; [exact A | reflexivity]].
  - rewrite <- IH. split.
    + intros [a [[u [U A]] E]]. exists (redirect r a). split; [| exact E].
      destruct (proj1 (split_exact r u _) (ex_intro _ a (conj A eq_refl))) as [v [V B]].
      exists v. split; [apply in_flat_map; eauto | exact B].
    + intros [b [[v [[u [U V]]%in_flat_map B]] E]].
      destruct (proj2 (split_exact r u b) (ex_intro _ v (conj V B))) as [a [A <-]]. eauto.
Qed.
Theorem disjoint_exact m x y : disjoint_regions m x y = true <->
  forall a b, in_extent x a -> in_extent y b -> byte_reached m a <> byte_reached m b.
Proof.
  unfold disjoint_regions. rewrite forallb_forall. setoid_rewrite forallb_forall. setoid_rewrite negb_true_iff. split.
  - intros D a b A B E.
    destruct (proj1 (ranges_exact m x _) (ex_intro _ a (conj A eq_refl))) as [u [U C]].
    destruct (proj1 (ranges_exact m y _) (ex_intro _ b (conj B eq_refl))) as [v [V C']].
    rewrite <- E in C'. specialize (D u U v V). rewrite (proj2 (share_exact u v)) in D; [discriminate | eauto].
  - intros D u U v V. apply not_true_is_false. intros [c [C C']]%share_exact.
    destruct (proj2 (ranges_exact m x c) (ex_intro _ u (conj U C))) as [a [A E]].
    destruct (proj2 (ranges_exact m y c) (ex_intro _ v (conj V C'))) as [b [B E']].
    apply (D a b A B). congruence.
Qed.

(* The reserved ranges are regions, and the last one ends with the address space. The numbers are those of K0.2's
   physical map, so a wrong constant in the shared definitions fails here. *)
Theorem reserved_regions :
  map (fun r => (is_region r, extent_end r)) reserved_ranges = [(true, 0x80000000); (true, 0x88000000); (true, 2 ^ 56)].
Proof. reflexivity. Qed.
Theorem reserved_exact a :
  (exists r, In r reserved_ranges /\ in_extent r a) <-> a < 2 ^ 56 /\ ~ (0x80000000 <= a < 0x87e00000).
Proof.
  unfold reserved_ranges, in_extent. rewrite address_width. change (2 ^ 56) with 0x100000000000000.
  unfold ram_base, fdt, ram_end. split.
  - intros [r [[<- | [<- | [<- | []]]] R]]; cbn in R; lia.
  - intros [A N]. destruct (N.ltb_spec a 0x80000000), (N.ltb_spec a 0x88000000);
      eexists; (split; [| shelve]); [left | left | right; left | right; right; left]; reflexivity.
    Unshelve. all: cbn; lia.
Qed.
(* The premise about the board: no second address in the address space reaches the RAM that a layout may use. Nothing
   here proves it. *)
Definition Unaliased (m : list Mirror) : Prop :=
  forall a b, ram_base <= a < fdt -> b < address_space -> byte_reached m b = byte_reached m a -> b = a.
Theorem fits_disjoint f L m : Fits f L -> Unaliased m ->
  (forall p q, p <> q -> disjoint_regions m (place_of L p) (place_of L q) = true) /\
  forall p r, In r reserved_ranges -> disjoint_regions m (place_of L p) r = true.
Proof.
  intros [_ [W [G _]]] U. unfold part_start, part_size in *. assert (T : fdt < address_space) by reflexivity.
  assert (I : forall p a, in_extent (place_of L p) a -> ram_base <= a < fdt)
    by (intros p a [H H']; specialize (W p); lia).
  split; [intros p q N | intros p r R]; apply disjoint_exact; intros a b A B E; symmetry in E;
    pose proof (I p a A) as J.
  - apply U in E; [| exact J | specialize (I q b B); lia]. subst b. destruct (G p q N), A, B; lia.
  - assert (K : exists r, In r reserved_ranges /\ in_extent r b) by eauto. apply reserved_exact in K as [B' O].
    apply U in E; [| exact J | exact B']. subst b. exact (O J).
Qed.
(* It holds without mirrors and with a device that appears twice. Where the RAM of one part shows that of another it
   fails, and so does the conclusion. *)
Theorem unaliased_none : Unaliased [].
Proof. intros a b _ _ E. exact E. Qed.
Theorem unaliased_device : Unaliased device_twice.
Proof.
  intros a b A _. cbn. unfold redirect, extent_end, ram_base, fdt in *. cbn.
  rewrite (proj2 (N.ltb_ge a _)), andb_false_r by lia.
  destruct (N.leb_spec 0x10000008 b), (N.ltb_spec b (0x10000008 + 8)); cbn [andb]; lia.
Qed.
Theorem aliased_parts :
  let a := place_of example_layout (DataPart RoleA) in
  let b := place_of example_layout (DataPart RoleB) in
  let m := [mirror b (extent_start a)] in
  Fits example_footprint example_layout /\ ~ Unaliased m /\
  disjoint_regions [] a b = true /\ disjoint_regions m a b = false.
Proof.
  assert (F : Fits example_footprint example_layout) by decided. split; [exact F | split; [| split; reflexivity]].
  intros U. pose proof (proj1 (fits_disjoint _ _ _ F U) (DataPart RoleA) (DataPart RoleB) ltac:(discriminate)) as D.
  vm_compute in D. discriminate.
Qed.

Print Assumptions disjoint_answers.
Print Assumptions share_exact.
Print Assumptions split_exact.
Print Assumptions ranges_exact.
Print Assumptions disjoint_exact.
Print Assumptions reserved_regions.
Print Assumptions reserved_exact.
Print Assumptions fits_disjoint.
Print Assumptions unaliased_none.
Print Assumptions unaliased_device.
Print Assumptions aliased_parts.
