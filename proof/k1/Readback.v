(* K1.7. Do the registers of all 16 entries mean what was asked for? *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
From K1 Require Import Address Region Napot Representable Rights Blocks Encoder Decoder.
Import ListNotations.
Local Open Scope Z_scope.

Definition same_setting (x y : Setting) : bool :=
  match x, y with
  | Inactive, Inactive => true
  | Opens e r w x, Opens e' r' w' x' =>
      (extent_start e =? extent_start e')%N && (extent_size e =? extent_size e')%N &&
      Bool.eqb r r' && Bool.eqb w w' && Bool.eqb x x'
  | _, _ => false
  end.
(* What is asked of entry i. After the end of the list that is Inactive. *)
Definition asked_at (asked : list Setting) (i : Z) : Setting := nth (Z.to_nat i) asked Inactive.
(* The registers are the model's own. Only the entries that its check of an access uses count. *)
Definition readback_matches (asked : list Setting) (c : vec (mword 8) 64) (v : vec (mword 64) 64) : bool :=
  (Z.of_nat (length asked) <=? sys_pmp_count) &&
  forallb (fun i => match decode_entry (vec_access_dec c i) (vec_access_dec v i) with
                    | Some s => same_setting s (asked_at asked i) | None => false end)
    (map Z.of_nat (seq 0 (Z.to_nat sys_pmp_count))).

(* Registers with these bytes and addresses, given with their entry, and zeros in all other entries. *)
Definition holding (l : list (Z * Z * Z)) : vec (mword 8) 64 * vec (mword 64) 64 :=
  fold_right (fun '(i, c, v) '(cs, vs) => (vec_update_dec cs i (Z_to_bv 8 c), vec_update_dec vs i (Z_to_bv 64 v)))
    (vector_init 64 (Z_to_bv 8 0), vector_init 64 (Z_to_bv 64 0)) l.
(* The thirteen cases of the specification. Accepted: just what was asked for, an address and rights left in an entry
   that is off, nothing at all, and an active entry 16, which the check of an access never uses. Refused: 16 bytes in
   place of 8, one more region, a TOR entry, a lock on an entry that is off, a missing region, a missing right, another
   start, the two in the other order, and a list of 17. Two controls of K1.7 have to fail here. *)
Theorem readback_answers :
  let small := (0, 0x1b, 0x20000000) in
  let code := (1, 0x1d, 0x200005ff) in
  let asked := [Opens (extent 0x80000000 8) true true false; Opens (extent 0x80001000 4096) true false true] in
  map (fun '(asked, l) => let '(c, v) := holding l in readback_matches asked c v)
    [(asked, [small; code]); (asked, [small; code; (2, 0x03, 0x200001ff)]); ([], []);
     (asked, [small; code; (16, 0x1f, 0x200001ff)]);
     (asked, [(0, 0x1b, 0x20000001); code]); (asked, [small; code; (15, 0x19, 0x200001ff)]);
     (asked, [small; code; (15, 0x0b, 0x200001ff)]); (asked, [small; code; (15, 0x80, 0)]);
     (asked, [small]); (asked, [(0, 0x19, 0x20000000); code]); (asked, [(0, 0x1b, 0x20000002); code]);
     (asked, [(1, 0x1b, 0x20000000); (0, 0x1d, 0x200005ff)]); (List.repeat Inactive 17, [])] =
  [true; true; true; true; false; false; false; false; false; false; false; false; false].
Proof. vm_compute. reflexivity. Qed.

Lemma same_exact x y : same_setting x y = true <-> x = y.
Proof.
  destruct x as [| [s n] r w x], y as [| [s' n'] r' w' x']; cbn; try (split; [discriminate | congruence]); [tauto |].
  rewrite !andb_true_iff, !N.eqb_eq, !eqb_true_iff. split; [intros [[[[-> ->] ->] ->] ->] | intros [=]; subst]; auto.
Qed.
Theorem readback_exact asked c v : readback_matches asked c v = true <->
  Z.of_nat (length asked) <= sys_pmp_count /\
  forall i, 0 <= i < sys_pmp_count -> Means (vec_access_dec c i) (vec_access_dec v i) (asked_at asked i).
Proof.
  assert (I : forall n i, In i (map Z.of_nat (seq 0 n)) <-> 0 <= i < Z.of_nat n).
  { intros n i. rewrite in_map_iff. setoid_rewrite in_seq. split; [intros (m & <- & M); lia |].
    intros N. exists (Z.to_nat i). lia. }
  unfold readback_matches. rewrite andb_true_iff, Z.leb_le, forallb_forall. apply and_iff_compat_l.
  setoid_rewrite I. change (Z.of_nat (Z.to_nat sys_pmp_count)) with sys_pmp_count.
  split; intros H i N; specialize (H i N).
  - apply decode_exact. destruct (decode_entry _ _) as [s |]; [f_equal; apply same_exact; exact H | discriminate].
  - apply decode_exact in H. rewrite H. apply same_exact. reflexivity.
Qed.

(* The decoder reads back what the encoder gives, although neither uses the other. And no other value decodes to e, so
   one that a board has changed in any bit decodes to another region or to none. *)
Theorem decode_inverse v e : decode_region v = Some e <-> encode_region e = Some v.
Proof.
  rewrite decode_region_exact, encode_exact. split; [intros [R D] | tauto]. split; [exact R |]. split; [| exact D].
  apply described_block in D as (q & k & W & ->); [| exact R]. apply block_bound in R. apply kept_exact.
  pose proof (bv_unsigned_in_range _ v). lia.
Qed.
(* What role r asks of the entry for part p, if the part is at e. The rights are those of the shared table. *)
Definition setting_for (r : Role) (p : Part) (e : Extent) : Setting :=
  let may op := authorised r op (object_of p) in
  if may ReadOp || may WriteOp || may ExecuteOp then Opens e (may ReadOp) (may WriteOp) (may ExecuteOp) else Inactive.
(* After a write that no lock stops. The false says that the next entry is no locked TOR entry. *)
Theorem written_decoded r p e v c w : pmpLocked c = false -> encode_region e = Some v ->
  exists stored, pmpWriteCfg c (config_for r p) = Interface.Ret stored /\
    decode_entry stored (pmpWriteAddr (pmpLocked c) false w v) = Some (setting_for r p e).
Proof.
  intros U (R & K & D)%encode_exact. assert (L : legal_config (config_for r p) = true) by (apply legal_needed; eauto).
  exists (config_for r p). split; [exact (legal_stored c _ U L) |]. rewrite U, K. apply decode_exact.
  pose proof (fun op => config_rights r op p) as A. unfold setting_for, Means in *.
  destruct r, p as [| | | | | | | | | [] | []]; cbn in A |- *; repeat split; auto; try reflexivity; intros []; apply A.
Qed.

Print Assumptions readback_answers.
Print Assumptions same_exact.
Print Assumptions readback_exact.
Print Assumptions decode_inverse.
Print Assumptions written_decoded.
