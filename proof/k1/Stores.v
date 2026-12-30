(* K1.9. A plain User store issues only authorised write requests, even before a fault. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K11 Require Import Shared.
From K1 Require Import Address Rights Slots Priority Windows.
Import ListNotations.
Local Open Scope N_scope.

Definition write_replies := (nat -> option bool + Arch.abort)%type.
Definition bus_piece := (AccessKind * N * N)%type.
Fixpoint bus_run {E A} (s : regstate) (replies : write_replies) (m : Defs.monad E A) {struct m}
    : option (list bus_piece * (A + E)) :=
  let record op q := @option_map (list bus_piece * (A + E)) (list bus_piece * (A + E))
    (fun '(es, x) => ((op, Z.to_N (bv_unsigned (Interface.MemReq.address q)), Interface.MemReq.size q) :: es, x)) in
  match m with
  | Interface.Ret x => Some ([], inl x)
  | Interface.Next o k =>
      match o in Interface.outcome _ T return
        (T -> write_replies -> option (list bus_piece * (A + E))) -> option (list bus_piece * (A + E)) with
      | Interface.RegRead r _ => fun go => go (register_lookup r s) replies
      | Interface.MemWrite q _ _ => fun go => record WriteOp q (go (replies O) (fun i => replies (S i)))
      | Interface.MemRead q => fun go => record ReadOp q (go (inl (Z_to_bv _ 0, Z_to_bv _ 0)) replies)
      | Interface.MemAddressAnnounce _ => fun go => go tt replies
      | Interface.ExtraOutcome e => fun _ => Some ([], inr e)
      | _ => fun _ => None
      end (fun x rs => bus_run s rs (k x))
  end.
Definition piece_allowed L r '((op, a, n) : bus_piece) :=
  match op with WriteOp => within_part L r WriteOp a n | _ => false end.

(* A plain User store of eight bytes, with every write accepted. *)
Definition adjacent_user : regstate :=
  register_set cur_privilege User
    (register_set pma_regions k03_regions (pmp_state (role_entries adjacent_layout RoleA))).
Definition store_trial (a : Z) :=
  let data := Z_to_bv 64 0x1122334455667788 in
  let m := checked_mem_write (Physaddr (Z_to_bv 64 a)) 8 data (Store Data) PBMT_PMA User tt false false false in
  let check := forallb (piece_allowed adjacent_layout RoleA) in
  match bus_run adjacent_user (fun _ => inl (Some true)) m with
  | Some (es, inl (Ok true)) => Some (es, None, check es)
  | Some (es, inl (Err (p, E_SAMO_Access_Fault _))) => Some (es, Some (address_value p), check es)
  | _ => None
  end.
Definition load_trial (a : Z) :=
  let m := checked_mem_read (Load Data) PBMT_PMA User (Physaddr (Z_to_bv 64 a)) 8 false false false false in
  match bus_run adjacent_user (fun _ => inl (Some true)) m with
  | Some (es, inl (Ok _)) => Some (es, None)
  | Some (es, inl (Err (p, E_Load_Access_Fault _))) => Some (es, Some (address_value p))
  | _ => None
  end.

Theorem store_answers :
  let data := Z_to_bv 64 0x1122334455667788 in
  let info := {| AccessInfo_eff_privilege := User; AccessInfo_pmlen := 0%Z; AccessInfo_as_guest := false |} in
  let va := vmem_write_addr (Virtaddr (Z_to_bv 64 0x80011ffc)) 8 data (Store Data) info false false false in
  let raw := write_ram Write_plain (Store Data) (Physaddr (Z_to_bv 64 0x80011ffc)) 8 data tt in
  (map store_trial [0x80011ff8; 0x80011ffc; 0x80011ff9; 0x80010ffc]%Z,
   map load_trial [0x80010ffc; 0x80011ffc]%Z,
   match bus_run adjacent_user (fun _ => inl (Some true)) va with
   | Some (es, inl (Err (Trap (User, ctx, _)))) =>
       match ExceptionContext_trap ctx with
       | E_SAMO_Access_Fault _ => Some (es, Z.to_N (bv_unsigned (ExceptionContext_excinfo ctx)))
       | _ => None end
   | _ => None end,
   match bus_run adjacent_user (fun _ => inl (Some true)) raw with
   | Some (es, inl true) => Some (es, forallb (piece_allowed adjacent_layout RoleA) es)
   | _ => None end) =
  ([Some ([(WriteOp, 0x80011ff8, 8)], None, true);
    Some ([(WriteOp, 0x80011ffc, 4)], Some 0x80012000, true);
    Some ([(WriteOp, 0x80011ff9, 1); (WriteOp, 0x80011ffa, 1); (WriteOp, 0x80011ffb, 1);
           (WriteOp, 0x80011ffc, 1); (WriteOp, 0x80011ffd, 1); (WriteOp, 0x80011ffe, 1);
           (WriteOp, 0x80011fff, 1)], Some 0x80012000, true);
    Some ([], Some 0x80010ffc, true)],
   [Some ([(ReadOp, 0x80010ffc, 4); (ReadOp, 0x80011000, 4)], None);
    Some ([(ReadOp, 0x80011ffc, 4)], Some 0x80012000)],
   Some ([], 0x80012000), Some ([(WriteOp, 0x80011ffc, 8)], false)).
Proof. vm_compute. reflexivity. Qed.

Local Open Scope Z_scope.

(* Reading registers leaves the requests and the replies for the rest of the store. *)
Lemma bus_registers {A B R E} s rs (m : Defs.monad E A) (k : A -> Defs.monadR R E B) x :
  result_in s m = Some (inl x) ->
  bus_run s rs (Defs.bind (Defs.liftR m) k) = bus_run s rs (k x).
Proof.
  unfold Defs.liftR, Defs.bind. induction m as [v | T o f IH]; [intros [= ->]; reflexivity |].
  destruct o; cbn; try discriminate. apply IH.
Qed.

(* Regrouping the steps of a program leaves the bus trace and the answer unchanged. *)
Lemma bus_assoc {A B C E} s rs (m : Defs.monad E A) (f : A -> Defs.monad E B) (g : B -> Defs.monad E C) :
  bus_run s rs (Defs.bind (Defs.bind m f) g) =
  bus_run s rs (Defs.bind m (fun x => Defs.bind (f x) g)).
Proof.
  unfold Defs.bind. revert rs. induction m as [v | T o k IH]; intros rs; [reflexivity |].
  destruct o; cbn; auto; rewrite IH; reflexivity.
Qed.

(* Catching an early return preserves every request made before it. *)
Lemma bus_catch {A E} s rs (m : Defs.monadR A E A) :
  bus_run s rs (Defs.catch_early_return m) =
  option_map (fun '(es, x) => (es, match x with
    | inl v | inr (inl v) => inl v | inr (inr e) => inr e end)) (bus_run s rs m).
Proof.
  unfold Defs.catch_early_return. revert rs. induction m as [v | T o k IH]; intros rs; [reflexivity |].
  destruct o; cbn; auto.
  all: try (rewrite IH; destruct (bus_run _ _ _) as [[es x] |]; reflexivity).
  lazymatch goal with e : _ + _ |- _ => destruct e; reflexivity end.
Qed.

(* For a plain store the memory attributes give an answer for any table of regions. *)
Lemma store_attributes s p width :
  exists x, result_in s (pmaCheck p width (Store Data) PBMT_PMA false) = Some (inl x).
Proof.
  cbn -[matching_pma_region register_lookup mag_pma_check].
  destruct (matching_pma_region _ _ _) as [[base size attr dt] |]; [| eexists; reflexivity].
  cbn -[is_aligned_paddr within_pma_mag mag_of_pma].
  destruct (PMA_writable attr); [| eexists; reflexivity].
  destruct (_ || _); [eexists; reflexivity |].
  destruct (PMAMisalignedExceptions_load_store _) as [[] |]; try (eexists; reflexivity).
  destruct (width <=? xlen_bytes); [destruct (mag_of_pma _ _) |]; eexists; reflexivity.
Qed.

(* With no tohost device an authorised piece misses every writable device. *)
Lemma store_not_device f L r s a n :
  Fits f L -> register_lookup htif_tohost_base s = None -> 1 <= n ->
  within_part L r WriteOp (address_value (Physaddr a)) (Z.to_N n) = true ->
  result_in s (within_mmio_writable (Physaddr a) n) = Some (inl false).
Proof.
  intros (_ & F & _) H N W. apply existsb_exists in W as (p & _ & W).
  apply andb_true_iff in W as [_ W]. apply andb_true_iff in W as [W _]. apply N.leb_le in W.
  destruct (F p) as (_ & _ & B & _). unfold part_start, ram_base in B.
  change (extent_start (place_of L p) <= Z.to_N (uint (a := 64) a))%N in W.
  assert (T : (uint (a := 64) a + n <=? uint plat_clint_base + uint plat_clint_size) = false).
  { apply Z.leb_gt. change (uint plat_clint_base + uint plat_clint_size) with 0x200c000. lia. }
  cbn -[uint register_lookup].
  unfold __id. rewrite T, Bool.andb_false_r. destruct (Z.geb _ _); cbn [result_in]; rewrite H; reflexivity.
Qed.

(* There is at least one piece and its size is 1, 2, 4 or 8 bytes. *)
Lemma store_split a width granule mode :
  In width [1; 2; 4; 8] ->
  exists count size, split_misaligned (Physaddr a) width granule mode = Interface.Ret (count, size) /\
    1 <= count /\ In size [1; 2; 4; 8].
Proof.
  intros W. unfold split_misaligned. cbv zeta.
  destruct (_ || _); [exists 1, width; split; [reflexivity | auto using Z.le_refl] |].
  assert (A : 0 <= count_trailing_zeros (N := 64) a).
  { unfold count_trailing_zeros, foreach_Z_down.
    set (body := fun i r : Z => _).
    assert (B : forall k off v, 0 <= v -> 0 <= foreach_Z_down' 63 0 1 off k v body).
    { induction k as [| k IH]; intros off v V; cbn [foreach_Z_down'];
        destruct (sumbool_of_bool _) as [Y | Y]; try exact V.
      apply IH. apply Z.leb_le in Y. unfold body. destruct (eq_vec _ _); assumption. }
    apply B. lia. }
  unfold split_access. cbv zeta.
  destruct W as [<- | [<- | [<- | [<- | []]]]];
    lazymatch goal with |- context [Z.min _ ?w] => let z := eval vm_compute in w in change w with z end;
    remember (Z.min _ _) as e; assert (E : In e [0; 1; 2; 3]) by (cbn [In]; lia);
    destruct E as [<- | [<- | [<- | [<- | []]]]]; try lia.
  all: eexists _, _; split; [reflexivity | split; [discriminate | cbn; auto]].
Qed.

(* RAM takes one reply, even if that reply reports an abort. *)
Lemma bus_ram {A R} s rs a n data (k : bool -> Defs.monadR R exception A) :
  bus_run s rs (Defs.bind (Defs.liftR (write_ram Write_plain (Store Data) (Physaddr a) n data tt)) k) =
  option_map (fun '(es, x) => ((WriteOp, address_value (Physaddr a), Z.to_N n) :: es, x))
    (bus_run s (fun i => rs (S i)) (k (match rs O with inl _ => true | inr _ => false end))).
Proof.
  rewrite address_value_bits. cbn -[bv_unsigned]. destruct (rs O) as [ok | []]; reflexivity.
Qed.

Theorem store_pieces :
  forall f L r asked s a width data replies, Fits f L -> window_of r L asked -> reads_as s asked ->
    register_lookup htif_tohost_base s = None -> In width [1; 2; 4; 8] ->
    exists es answer,
      bus_run s replies (checked_mem_write (Physaddr a) width data (Store Data) PBMT_PMA User tt false false false)
        = Some (es, answer) /\ Forall (fun e => piece_allowed L r e = true) es.
Proof.
  intros f L r asked s a width data replies F W R H I.
  pose proof (fun p n => window_exact f L r asked s p n WriteOp F W R) as P. cbn [access_of] in P.
  assert (C : exists x, result_in s (check_pma_with_pmp_priority (Store Data) PBMT_PMA User (Physaddr a) width false)
    = Some (inl x)).
  { unfold check_pma_with_pmp_priority. rewrite result_bind.
    destruct (store_attributes s (Physaddr a) width) as [[info | e] ->]; [eexists; reflexivity |].
    rewrite result_bind, P by (cbn [In] in I; lia). eexists; reflexivity. }
  unfold checked_mem_write. rewrite bus_catch.
  destruct C as [[info | e] C]; rewrite (bus_registers _ _ _ _ _ C).
  2: { eexists _, _. split; [reflexivity | constructor]. }
  cbn [Defs.bind Defs.returnR Interface.iMon_bind].
  destruct (store_split a width (Phys_Mem_Access_Info_granule_size_exp info)
    (Phys_Mem_Access_Info_splittable info) I) as (count & size & -> & B & D).
  cbn [Defs.bind Defs.liftR Defs.try_catch Interface.iMon_bind misaligned_order sys_misaligned_order_decreasing
    write_kind_of_flags returnM Defs.returnm].
  assert (N : 1 <= size <= 4096) by (cbn [In] in D; lia).
  lazymatch goal with |- context [Defs.bind (Defs.untilMT _ _ ?test ?step) ?k] =>
    set (done := test); set (body := step); set (finish := k) end.
  (* At piece i the loop limit is count - i. The remaining replies are arbitrary. *)
  assert (Loop : forall limit acc i ok rs, i < count -> limit = count - i ->
    exists es x, bus_run s rs (Defs.bind (Defs.untilMT' limit (false, i, ok) done body acc) finish) =
      Some (es, x) /\ Forall (fun e => piece_allowed L r e = true) es).
  { intro limit. induction limit as [limit IH] using (well_founded_induction (Zwf_well_founded 0)).
    intros [acc] i ok rs J T.
    cbn [Defs.untilMT']. destruct (Z_ge_dec limit 0); [| lia].
    unfold body at 1. cbv iota beta. rewrite !bus_assoc.
    rewrite bus_registers with (x := eq_refl true) by reflexivity.
    set (b := add_vec_int _ (i * size)).
    rewrite bus_assoc, (bus_registers _ _ _ _ _ (P (Physaddr b) size N)).
    destruct (within_part _ _ _ _ _) eqn:A.
    2: { eexists _, _. split; [reflexivity | constructor]. }
    unfold Defs.bind0. rewrite bus_assoc.
    cbn [Defs.bind Defs.returnR Interface.iMon_bind].
    rewrite bus_assoc, (bus_registers _ _ _ _ _ (store_not_device f L r s b size F H (proj1 N) A)).
    rewrite !bus_assoc, bus_ram.
    cbn [Defs.bind Defs.returnR Interface.iMon_bind].
    destruct (Z.eqb_spec i (count - 1)).
    - eexists _, _. split; [reflexivity | constructor; [exact A | constructor]].
    - cbn [Defs.bind Defs.returnR Interface.iMon_bind done].
      lazymatch goal with |- context [Defs.untilMT' ?l (_, _, ?v) _ _ ?w] =>
        destruct (IH l ltac:(unfold Zwf; lia) w (i + 1) v (fun j => rs (S j)) ltac:(lia) ltac:(lia))
          as (es & x & U & V) end.
      unfold Defs.bind in U. rewrite U. eexists _, _. split; [reflexivity | constructor; assumption]. }
  destruct (Loop count (Defs.Zwf_guarded count) 0 true replies ltac:(lia) ltac:(lia)) as (es & x & U & V).
  unfold Defs.untilMT. cbv beta iota zeta. rewrite U. eexists _, _. split; [reflexivity | exact V].
Qed.

Print Assumptions store_answers.
Print Assumptions bus_registers.
Print Assumptions bus_assoc.
Print Assumptions bus_catch.
Print Assumptions store_attributes.
Print Assumptions store_not_device.
Print Assumptions store_split.
Print Assumptions bus_ram.
Print Assumptions store_pieces.
