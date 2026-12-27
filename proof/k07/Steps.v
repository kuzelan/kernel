(* K0.7. One instruction at a general base. K0.5 and K0.6 computed with literal
   addresses, so each new address cost a new proof. Here the address is a
   variable, and the facts the model tests about it are lemmas. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The two pages fit in profile RAM and the User page is a legal window. *)
Definition Allowed b := b mod 4096 = 0 /\ 0x80000000 <= b /\ b + 8192 <= 0x87e00000.
Definition InRam a := 0x80000000 <= a < 0x87e00000 /\ a mod 4 = 0.
Definition Inside b a (machine : bool) :=
  Allowed b /\ InRam a /\ if machine then a + 4 <= b + 4096 else b + 4096 <= a /\ a + 4 <= b + 8192.
Definition slots_at b i := Z_to_bv 64 (if i =? 0 then b / 4 + 1535 else 0).

Lemma inside b o (machine : bool) : Allowed b -> o mod 4 = 0 ->
  0 <= o /\ (if machine then o + 4 <= 4096 else 4096 <= o /\ o + 4 <= 8192) -> Inside b (b + o) machine.
Proof.
  intros (D & L & H) M O. split; [repeat split; assumption |].
  split; [split; [destruct machine; lia | Z.to_euclidean_division_equations; lia] | destruct machine; lia].
Qed.

(* 64-bit words. Sums and differences wrap in the same way on both sides. *)
Definition Word x := 0 <= x < 18446744073709551616.
Lemma word_value x : Word x -> bv_unsigned (Z_to_bv 64 x) = x.
Proof. exact (Z_to_bv_small 64 x). Qed.
Lemma uint_word x : Word x -> uint (a := 64) (Z_to_bv 64 x) = x.
Proof.
  intro H. change (Z.of_N (Z.to_N (bv_unsigned (Z_to_bv 64 x))) = x).
  rewrite word_value by exact H. exact (Z2N.id x (proj1 H)).
Qed.
Lemma add_word x y : add_vec (n := 64) (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x + y).
Proof.
  apply bv_eq. change (bv_unsigned (bv_add (Z_to_bv 64 x) (Z_to_bv 64 y)) = bv_unsigned (Z_to_bv 64 (x + y))).
  rewrite bv_add_unsigned, !Z_to_bv_unsigned. symmetry. apply Zplus_mod.
Qed.
Lemma sub_word x y : sub_vec (n := 64) (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x - y).
Proof.
  apply bv_eq. change (bv_unsigned (bv_sub (Z_to_bv 64 x) (Z_to_bv 64 y)) = bv_unsigned (Z_to_bv 64 (x - y))).
  rewrite bv_sub_unsigned, !Z_to_bv_unsigned. symmetry. apply Zminus_mod.
Qed.
Lemma extend_word (x : bv 64) : zero_extend' (n := 64) 64 x = x.
Proof. apply bv_eq, bv_zero_extend_unsigned. discriminate. Qed.
Lemma extend_bits (x : bv 32) : zero_extend' (n := 32) 32 x = x.
Proof. apply bv_eq, bv_zero_extend_unsigned. discriminate. Qed.

(* Clearing the two low bits of an aligned address changes nothing. The model
   does this when it writes a saved PC and when it returns to one. *)
Lemma aligned_word x : x mod 4 = 0 ->
  update_subrange_vec_dec (n := 64) (Z_to_bv 64 x) 1 0 (Z_to_bv 2 0) = Z_to_bv 64 x.
Proof.
  intro D.
  change (update_subrange_vec_dec (n := 64) (Z_to_bv 64 x) 1 0 (Z_to_bv 2 0)) with
    (bv_concat 64 (bv_extract 2 62 (Z_to_bv 64 x)) (bv_concat 2 (Z_to_bv 2 0) (bv_extract 0 0 (Z_to_bv 64 x)))).
  apply bv_eq. rewrite !concat_sum, !bv_extract_unsigned, !Z_to_bv_unsigned by reflexivity.
  etransitivity; [|symmetry; apply Z_to_bv_unsigned].
  rewrite !Z.shiftr_div_pow2 by discriminate. unfold bv_wrap.
  change (bv_modulus 64) with 18446744073709551616. change (bv_modulus 62) with 4611686018427387904.
  change (bv_modulus 2) with 4. change (bv_modulus 0) with 1.
  change (2 ^ Z.of_N 2) with 4. change (2 ^ Z.of_N 0) with 1.
  Z.to_euclidean_division_equations; lia.
Qed.

(* Every test that the generated fetch makes on its address. *)
Record Fetchable (pc : bv 64) : Prop := {
  even : neq_vec (access_vec_dec (a := 64) pc 0) ('b"0") = false;
  aligned_bit : neq_vec (access_vec_dec (a := 64) pc 1) ('b"0") = false;
  virtual_aligned : is_aligned_vaddr (Virtaddr pc) 4 = true;
  physical_aligned : is_aligned_paddr (Physaddr pc) 4 = true;
  first_part : add_vec_int (a := 64) pc 0 = pc;
  not_device : (uint plat_clint_base <=? uint (a := 64) pc) &&
    (uint (a := 64) pc + 4 <=? uint plat_clint_base + uint plat_clint_size) = false;
  main_memory : matching_pma_region k03_regions (Physaddr pc) 4 = nth_error k03_regions 1
}.

Lemma low_bit a i : InRam a -> i = 0 \/ i = 1 ->
  neq_vec (access_vec_dec (a := 64) (Z_to_bv 64 a) i) ('b"0") = false.
Proof.
  intros [R D] I. replace (access_vec_dec (a := 64) (Z_to_bv 64 a) i) with (Z_to_bv 1 0).
  { vm_compute. reflexivity. }
  assert (Word a) as V by (unfold Word; lia).
  destruct I as [-> | ->]; apply bv_eq.
  1: change (0 = bv_unsigned (bv_extract 0 1 (Z_to_bv 64 a))).
  2: change (0 = bv_unsigned (bv_extract 1 1 (Z_to_bv 64 a))).
  all: rewrite bv_extract_unsigned, word_value, Z.shiftr_div_pow2 by first [exact V | discriminate].
  all: unfold bv_wrap; change (bv_modulus 1) with 2.
  1: change (2 ^ Z.of_N 0) with 1. 2: change (2 ^ Z.of_N 1) with 2.
  all: Z.to_euclidean_division_equations; lia.
Qed.

Lemma subset_word a o n : 0x80000000 <= a < 0x87e00000 -> 0 <= o <= 0x80000000 -> 0 <= n < 0x10000000 ->
  range_subset (n := 64) (Z_to_bv 64 a) (Z_to_bv 64 4) (Z_to_bv 64 o) (Z_to_bv 64 n) = (a + 4 - o <=? n).
Proof.
  intros A O N. unfold range_subset, zopz0zIzJ_u.
  rewrite !add_word, !sub_word, !uint_word by (unfold Word; lia).
  destruct (Z.leb_spec (a + 4 - o) n), (Z.leb_spec (a - o) (o + n - o)),
    (Z.leb_spec (a + 4 - o) (o + n - o)), (Z.leb_spec (a - o) (a + 4 - o)); cbn [andb]; lia || reflexivity.
Qed.

Lemma ram_region a : InRam a ->
  matching_pma_region k03_regions (Physaddr (Z_to_bv 64 a)) 4 = nth_error k03_regions 1.
Proof.
  intros [R _]. unfold matching_pma_region.
  match goal with |- context [zero_extend' 64 ?x] =>
    change (zero_extend' 64 x) with (zero_extend' (n := 64) 64 (Z_to_bv 64 a)) end.
  rewrite extend_word. change (to_bits 64 4) with (Z_to_bv 64 4).
  cbn [matching_pma_region_bits_range k03_regions PMA_Region_base PMA_Region_size].
  match goal with |- (if ?test then _ else _) = _ => change test with
    (range_subset (n := 64) (Z_to_bv 64 a) (Z_to_bv 64 4) (Z_to_bv 64 0x2000000) (Z_to_bv 64 0xc000)) end.
  rewrite subset_word, (proj2 (Z.leb_gt _ _)) by lia.
  match goal with |- (if ?test then _ else _) = _ => change test with
    (range_subset (n := 64) (Z_to_bv 64 a) (Z_to_bv 64 4) (Z_to_bv 64 0x80000000) (Z_to_bv 64 0x8000000)) end.
  rewrite subset_word, (proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

Lemma fetchable a : InRam a -> Fetchable (Z_to_bv 64 a).
Proof.
  intro I. pose proof I as [R D]. assert (Word a) as V by (unfold Word; lia).
  assert (Z.rem a 4 = 0) as D' by (rewrite Z.rem_mod_nonneg by lia; exact D).
  constructor.
  - apply low_bit; tauto.
  - apply low_bit; tauto.
  - unfold is_aligned_vaddr. rewrite uint_word, D' by exact V. reflexivity.
  - unfold is_aligned_paddr. rewrite uint_word, D' by exact V. reflexivity.
  - change (add_vec (n := 64) (Z_to_bv 64 a) (Z_to_bv 64 0) = Z_to_bv 64 a).
    rewrite add_word, Z.add_0_r. reflexivity.
  - rewrite uint_word by exact V. change (uint plat_clint_base) with 0x2000000.
    change (uint plat_clint_size) with 0xc000.
    rewrite (proj2 (Z.leb_gt (a + 4) _)) by lia. apply Bool.andb_false_r.
  - exact (ram_region a I).
Qed.

(* Decode the User window at a general base. The encoded address is a run of
   nine ones below the page number, so compare it bit by bit. *)
Lemma split_bit k x i : 0 <= x < 1024 -> 0 <= i ->
  Z.testbit (k * 2^10 + x) i = if i <? 10 then Z.testbit x i else Z.testbit k (i - 10).
Proof.
  intros X I. change (2^10) with 1024. destruct (Z.ltb_spec i 10).
  - rewrite <- (Z.mod_pow2_bits_low (k * 1024 + x) 10 i) by assumption. f_equal.
    change (2^10) with 1024. Z.to_euclidean_division_equations; lia.
  - replace i with (i - 10 + 10) at 1 by lia. rewrite <- Z.div_pow2_bits by lia. f_equal.
    change (2^10) with 1024. Z.to_euclidean_division_equations; lia.
Qed.

Lemma window b a prev : Allowed b -> InRam a ->
  pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 4) (slot_cfg 0) (slots_at b 0) prev =
  Ret (pmpRangeMatch (b + 4096) (b + 8192) a 4).
Proof.
  intros (D & L & H) [R _]. set (k := b / 4096 + 1).
  assert (b = k * 4096 - 4096) as B by (unfold k; Z.to_euclidean_division_equations; lia).
  set (p := k * 2^10 + 511).
  replace (slots_at b 0) with (Z_to_bv 64 p) by
    (unfold slots_at, p; cbn [Z.eqb]; f_equal; rewrite B; change (2^10) with 1024;
     Z.to_euclidean_division_equations; lia).
  assert (Word p /\ Word (k * 2^10 + 512) /\ Word (k * 2^10)) as (V & V' & V0)
    by (unfold Word, p; change (2^10) with 1024; lia).
  assert (xor_vec (n := 64) (Z_to_bv 64 p) (add_vec_int (a := 64) (Z_to_bv 64 p) 1) = Z_to_bv 64 1023) as X.
  { change (add_vec_int (a := 64) (Z_to_bv 64 p) 1) with (add_vec (n := 64) (Z_to_bv 64 p) (Z_to_bv 64 1)).
    rewrite add_word. unfold p at 2. rewrite <- Z.add_assoc. change (511 + 1) with 512. apply bv_eq.
    change (bv_unsigned (bv_xor (Z_to_bv 64 p) (Z_to_bv 64 (k * 2^10 + 512))) = 1023).
    rewrite bv_xor_unsigned, !word_value by assumption.
    apply Z.bits_inj'. intros i I. unfold p. rewrite Z.lxor_spec, !split_bit by lia.
    change 1023 with (0 * 2^10 + 1023). rewrite split_bit by lia.
    destruct (Z.ltb_spec i 10); [|rewrite Z.bits_0; apply Bool.xorb_nilpotent].
    rewrite <- Z.lxor_spec. reflexivity. }
  assert (and_vec (n := 64) (Z_to_bv 64 p) (not_vec (n := 64) (Z_to_bv 64 1023)) = Z_to_bv 64 (k * 2^10)) as A.
  { apply bv_eq.
    change (bv_unsigned (bv_and (Z_to_bv 64 p) (bv_not (Z_to_bv 64 1023))) = bv_unsigned (Z_to_bv 64 (k * 2^10))).
    rewrite bv_and_unsigned, !word_value by assumption.
    change (bv_unsigned (bv_not (Z_to_bv 64 1023))) with (Z.ones 54 * 2^10 + 0).
    apply Z.bits_inj'. intros i I. pose proof (split_bit k 0 i ltac:(lia) I) as K. rewrite Z.add_0_r in K.
    unfold p. rewrite Z.land_spec, K, !split_bit by lia. destruct (Z.ltb_spec i 10).
    - rewrite Z.bits_0. apply Bool.andb_false_r.
    - rewrite <- Z.land_spec, Z.land_ones by lia. f_equal. apply Z.mod_small.
      unfold k. change (2^54) with 18014398509481984. Z.to_euclidean_division_equations; lia. }
  change (pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 4) (slot_cfg 0) (Z_to_bv 64 p) prev) with
    (let mask := xor_vec (n := 64) (Z_to_bv 64 p) (add_vec_int (a := 64) (Z_to_bv 64 p) 1) in
     let first := uint (a := 64) (and_vec (n := 64) (Z_to_bv 64 p) (not_vec (n := 64) mask)) in
     Ret (pmpRangeMatch (first * 4) ((first + uint (a := 64) mask + 1) * 4)
       (uint (a := 64) (Z_to_bv 64 a)) (uint (a := 64) (Z_to_bv 64 4))) : M pmpAddrMatch).
  cbv zeta. rewrite X, A, !uint_word by first [assumption | unfold Word; lia].
  f_equal. f_equal; rewrite B; change (2^10) with 1024; lia.
Qed.

Definition slot_match (machine : bool) := if machine then PMP_NoMatch else PMP_Match.
Lemma window_side b a machine prev : Inside b a machine ->
  pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 4) (slot_cfg 0) (slots_at b 0) prev =
  Ret (slot_match machine).
Proof.
  intros (A & R & I). rewrite window by assumption. f_equal. unfold pmpRangeMatch, slot_match. destruct machine.
  - rewrite (proj2 (Z.leb_le (a + 4) (b + 4096))) by lia. reflexivity.
  - rewrite (proj2 (Z.leb_gt (a + 4) (b + 4096))), (proj2 (Z.leb_gt (b + 8192) a)),
      (proj2 (Z.leb_le (b + 4096) a)), (proj2 (Z.leb_le (a + 4) (b + 8192))) by lia. reflexivity.
Qed.

(* The controls that no instruction here writes. *)
Record Fixed b s : Prop := {
  deadline_zero : register_lookup mtimecmp s = Z_to_bv 64 0;
  software_idle : register_lookup msip s = Z_to_bv 32 0;
  count_enabled : register_lookup mcountinhibit s = Z_to_bv 32 0;
  count_unfiltered : register_lookup minstretcfg s = Z_to_bv 64 0;
  hart_active : register_lookup hart_state s = HART_ACTIVE tt;
  slot_controls : register_lookup pmpcfg_n s = vec_init_fn 64 slot_cfg;
  slot_addresses : register_lookup pmpaddr_n s = vec_init_fn 64 (slots_at b);
  memory_map : register_lookup pma_regions s = k03_regions;
  hart_zero : register_lookup mhartid s = Z_to_bv 64 0;
  no_host : register_lookup htif_tohost_base s = None;
  machine_environment : register_lookup menvcfg s = Z_to_bv 64 0;
  supervisor_environment : register_lookup senvcfg s = Z_to_bv 64 0;
  no_enables : register_lookup mie s = Z_to_bv 64 0;
  no_landing_pad : register_lookup elp s = Z_to_bv 1 0;
  no_trigger : register_lookup written_trigger_index s = None;
  fixed_isa_word : register_lookup misa s = Z_to_bv 64 0x8000000000100100;
  trap_vector : register_lookup mtvec s = Z_to_bv 64 (b + 4);
  undelegated : register_lookup medeleg s = Z_to_bv 64 0;
  guest_undelegated : register_lookup hedeleg s = Z_to_bv 64 0
}.
(* Between calls, about to fetch at a. Every other register is free. *)
Record At b s (pending : bool) a (machine mpie : bool) : Prop := {
  fixed : Fixed b s;
  at_address : register_lookup PC s = Z_to_bv 64 a;
  at_privilege : register_lookup cur_privilege s = destination machine;
  at_status : register_lookup mstatus s = status mpie false false false;
  at_timer : register_lookup mip s = pending_word pending
}.

(* Reads through the recorded writes, without comparing whole states. *)
Ltac through_writes :=
  unfold ready, rsample; cbn [updated List.fold_left List.app projT1 projT2 put_reg];
  repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity];
  first [eassumption | reflexivity].
Ltac at_facts S :=
  destruct S as [[? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ? ?].
Lemma at_ready b s p a machine mpie : At b s p a machine mpie -> At b (ready s) true a machine mpie.
Proof. intro S. at_facts S. constructor; [constructor|..]; through_writes. Qed.

(* Step the generated program. Stop at a test that depends on the address,
   answer it with its lemma, then go on. *)
Ltac head_with f := lazymatch goal with |- @Performs ?A ?m ?s ?t ?x ?w ?b ?n =>
  let u := f t in change (@Performs A m s u x w b n) end.
Ltac to_head t := eval lazy head in t.
Ltac to_test t := eval lazy head beta iota zeta delta -[matching_pma_region is_aligned_paddr pmpMatchAddr
  pmpCheckRWX add_vec_int isRVC update_subrange_vec_dec] in t.
Ltac to_range t := eval lazy head beta iota zeta delta -[Z.geb] in t.
Ltac to_call t := eval lazy head beta iota zeta delta -[fetch ext_decode execute] in t.
Tactic Notation "consume" constr(name) :=
  let r := eval cbv beta in (name : register) in
  lazymatch goal with H : register_lookup r ?s = _ |- Performs _ ?s _ _ _ _ _ =>
    eapply (performs_read _ _ r); [exact H |] end.

(* The sixteen protection slots, from the first test on. W answers that one
   and the rest are off. Machine is allowed when all of them miss. *)
Ltac slots W :=
  lazymatch goal with |- context [pmpMatchAddr ?a ?w ?c ?d ?e] =>
    let r := lazymatch type of W with context [Ret ?r] => r end in
    replace (pmpMatchAddr a w c d e) with (Ret r : M pmpAddrMatch) by (symmetry; exact (W e)) end;
  lazymatch type of W with
  | context [PMP_Match] => head_with to_test; lazymatch goal with |- context [pmpCheckRWX ?c ?a] =>
      replace (pmpCheckRWX c a) with (Ret true : M bool) by (vm_compute; reflexivity) end
  | _ => do 15 (consume pmpcfg_n; consume pmpaddr_n; do 2 consume pmpcfg_n; consume pmpaddr_n; head_with to_test;
      lazymatch goal with |- context [pmpMatchAddr ?a ?w ?c ?d ?e] =>
        replace (pmpMatchAddr a w c d e) with (Ret PMP_NoMatch : M pmpAddrMatch) by (vm_compute; reflexivity) end)
  end.

(* One aligned four-byte read, from the memory-region test to the bus. *)
Ltac checked_read F W R L pc :=
  head_with to_test; rewrite (main_memory _ F); head_with to_test; rewrite (physical_aligned _ F);
  do 2 consume pmpcfg_n; consume pmpaddr_n; head_with to_test;
  change (add_vec_int (bits_of_physaddr (Physaddr pc)) (0 * 4)) with (add_vec_int (a := 64) pc 0);
  rewrite (first_part _ F); slots W; consume mhartid; head_with to_range;
  lazymatch goal with |- context [if ?c then false else ?e] =>
    replace (if c then false else e) with false by (symmetry; exact (not_device _ F)) end;
  consume htif_tohost_base; head_with to_head; eapply performs_fetch; [exact R | exact L |].

(* The bus reply as the generated reader reassembles it. *)
Definition received (x : bv 32) : mword 32 :=
  autocast (T := mword) (autocast (T := mword) (m := 32) (n := 32)
    (update_subrange_vec_dec (zeros' (8 * 1 * 4)) (8 * (0 + 1) * 4 - 1) (8 * 0 * 4)
      (autocast (T := mword) (from_bytes_le 4 (Defs.bytes_of_bv (n := 4) x))))).
Record Encodes w inst : Prop := {
  reassembled : received (Z_to_bv 32 w) = Z_to_bv 32 w;
  full_width : isRVC (subrange_vec_dec (n := 32) (Z_to_bv 32 w) 15 0) = Ret false;
  decoded : ext_decode (Z_to_bv 32 w) = Ret inst
}.

Lemma fetches mem b s p a machine mpie w inst :
  At b s p a machine mpie -> Inside b a machine -> Encodes w inst -> read_le32 mem a = w ->
  Performs mem s (fetch tt) (F_Base (Z_to_bv 32 w)) [] [bus_event a (Z_to_bv 32 w)] (if machine then 95 else 20).
Proof.
  intros S I [Up Lo _] L. pose proof I as (_ & R & _). pose proof (fetchable a R) as F.
  pose proof (fun prev => window_side b a machine prev I) as W. clear I. at_facts S.
  set (pc := Z_to_bv 64 a) in *.
  destruct machine; cbn [destination slot_match] in *;
    do 3 consume PC; rewrite (even _ F); consume PC; rewrite (aligned_bit _ F); consume PC; rewrite (virtual_aligned _ F);
    do 2 consume PC; consume mstatus; consume cur_privilege; consume senvcfg; consume menvcfg; consume senvcfg; consume cur_privilege;
    consume pma_regions; change (bits_of_virtaddr (Virtaddr pc)) with pc; rewrite extend_word;
    checked_read F W R L pc; head_with to_test;
    lazymatch goal with |- context [isRVC (subrange_vec_dec ?v 15 0)] =>
      replace v with (Z_to_bv 32 w) by (symmetry; exact Up) end;
    lazymatch goal with |- context [isRVC ?v] => replace (isRVC v) with (Ret false : M bool) by (symmetry; exact Lo) end;
    apply performs_done; reflexivity.
Qed.

(* The checks inside a User fetch as separate read-only queries, in K0.6's
   record. They add no step and hold for every allowed base. *)
Lemma user_site mem b s p a mpie w inst :
  At b s p a false mpie -> Inside b a false -> Encodes w inst -> read_le32 mem a = w ->
  SiteFacts mem s a User (Z_to_bv 32 w) /\ pmp_match s 0 (Z_to_bv 64 a) = Ret PMP_Match /\
  pmpCheckRWX (vec_access_dec (register_lookup pmpcfg_n s) 0) (InstructionFetch tt) = Ret true.
Proof.
  intros S I E L. pose proof (fetches mem b s p a false mpie w inst S I E L) as Fe. destruct E as [Up _ _].
  pose proof I as (_ & R & _). pose proof (fetchable a R) as F.
  pose proof (fun prev => window_side b a false prev I) as W. clear I. at_facts S.
  set (pc := Z_to_bv 64 a) in *. cbn [destination slot_match] in *. split; [constructor; fold pc|].
  - split; assumption.
  - split; reflexivity.
  - split; [exact (virtual_aligned _ F) | split; [exact (physical_aligned _ F) | reflexivity]].
  - eexists. consume senvcfg. consume menvcfg. consume senvcfg. consume cur_privilege.
    apply performs_done. do 4 f_equal. apply extend_word.
  - eexists. do 2 consume pmpcfg_n. consume pmpaddr_n. head_with to_test. slots W. apply performs_done. reflexivity.
  - eexists. consume pma_regions. head_with to_test. rewrite (main_memory _ F). head_with to_test. rewrite (physical_aligned _ F).
    apply performs_done. reflexivity.
  - split; reflexivity.
  - eexists. consume pma_regions. checked_read F W R L pc. apply performs_done. do 2 f_equal. exact Up.
  - eexists. exact Fe.
  - unfold pmp_match. cbn [Z.eqb].
    repeat lazymatch goal with H : register_lookup (R_vector_64_bitvector_8 pmpcfg_n) s = _ |- _ => rewrite H; clear H
      | H : register_lookup (R_vector_64_bitvector_64 pmpaddr_n) s = _ |- _ => rewrite H; clear H end.
    split; [exact (W _) | vm_compute; reflexivity].
Qed.

(* Sail wraps each function that may return early. A run that finished
   raised nothing, so the wrapper passes its result on. *)
Lemma performs_lift {A B} mem s (m : M A) (k : A -> Defs.monadR B exception B) x ws bs n y vs cs j :
  Performs mem s m x ws bs n ->
  Performs mem (updated ws s) (Defs.catch_early_return (k x)) y vs cs j ->
  Performs mem s (Defs.catch_early_return (Defs.bind (Defs.liftR m) k)) y (ws ++ vs) (bs ++ cs) (n + j).
Proof.
  intros (es & E & <- & <- & <-) (fs & F & <- & <- & <-). exists (es ++ fs).
  split; [|split; [apply writes_app | split; [apply buses_app | apply List.length_app]]].
  rewrite updated_app. revert E F. generalize (updated (writes es) s) as t. intros t.
  revert s es. induction m as [a | T e c IH]; intros s es; cbn [exec].
  - intros E F. inversion E; subst. exact F.
  - destruct (respond mem s e) as [[v u]|] eqn:R; [|discriminate].
    destruct (exec mem u (c v)) as [[[a t'] gs]|] eqn:K; [|discriminate].
    cbn [prepend]. intros E F. inversion E; subst. specialize (IH v u gs K F).
    destruct e; cbn [respond answer] in R; try discriminate.
    all: lazymatch goal with |- exec _ _ (Defs.catch_early_return (Defs.bind (Defs.liftR (Next ?o ?c)) ?k)) = _ =>
      change (Defs.catch_early_return (Defs.bind (Defs.liftR (Next o c)) k)) with
        (Next o (fun w => Defs.catch_early_return (Defs.bind (Defs.liftR (c w)) k))) end;
      cbn [exec respond answer]; rewrite R || (inversion R; subst); rewrite IH; reflexivity.
Qed.

Lemma performs_as {A} mem s (m : M A) x ws bs n y vs cs j :
  Performs mem s m x ws bs n -> x = y -> ws = vs -> bs = cs -> n = j -> Performs mem s m y vs cs j.
Proof. intros H -> -> -> ->. exact H. Qed.

(* The active step of any instruction, given what its own execution does. *)
Definition info machine w inst :=
  {| instr_info_fetch_privilege := destination machine;
     instr_info_fetch_trigger_reentrance := machine;
     instr_info_instbits := Z_to_bv 32 w;
     instr_info_fetched_instruction := inst;
     instr_info_executed_instruction := Some inst;
     instr_info_compressed := false |}.

Lemma reentrant mpie : eq_vec (_get_Mstatus_MIE (status mpie false false false)) ('b"0") = true.
Proof. destruct mpie; vm_compute; reflexivity. Qed.

Lemma active mem b s p a next machine mpie w inst res index ws n :
  At b s p a machine mpie -> Inside b a machine -> Encodes w inst -> read_le32 mem a = w -> next = a + 4 ->
  Performs mem (updated [put_reg nextPC (Z_to_bv 64 next)] s) (execute inst) res ws [] n ->
  match res with ExecuteAs _ => False | _ => True end ->
  Performs mem s (run_hart_active index) (Step_Execute (res, info machine w inst))
    (put_reg nextPC (Z_to_bv 64 next) :: ws) [bus_event a (Z_to_bv 32 w)] ((if machine then 110 else 34) + n).
Proof.
  intros S I E L -> Ex As. pose proof (fetches mem b s p a machine mpie w inst S I E L) as Fe.
  destruct E as [_ _ D]. at_facts S. destruct machine; cbn [destination] in *; (eapply performs_as;
    [ do 2 consume cur_privilege; consume mie; consume cur_privilege; consume PC; do 2 consume cur_privilege; try consume mstatus;
      head_with to_call; eapply (performs_lift _ _ (fetch tt)); [exact Fe |]; cbn [updated List.fold_left];
      consume PC; consume cur_privilege; consume PC; consume cur_privilege; head_with to_call;
      lazymatch goal with |- context [ext_decode ?v] =>
        replace (ext_decode v) with (Ret inst : M instruction) by (symmetry; exact D) end;
      consume elp; consume PC; eapply performs_write; [exact (add_word a 4) |];
      head_with to_call; eapply (performs_lift _ _ (execute inst)); [exact Ex |];
      destruct res; try contradiction; apply performs_done; unfold info; rewrite ?extend_bits, ?reentrant; reflexivity
    | reflexivity | rewrite ?List.app_nil_r; reflexivity | reflexivity | cbn; lia]).
Qed.

(* One predicted call. The generated call opens with the timer sample and the
   retirement flag, runs its active step, then finishes from that result. The
   active result, not the Boolean of the call, decides retirement. *)
Record Row := {
  row_pc : Z;
  row_word : Z;
  row_result : Step;
  row_writes : list update;
  row_count : nat
}.
Definition row_bus row := bus_event (row_pc row) (Z_to_bv 32 (row_word row)).
Definition opening : list update := [put_reg mip (pending_word true); put_reg minstret_increment true].
Definition Call mem index (pending : bool) s row : Prop := exists active_writes last_writes n j,
  Prefix mem s (try_step index false) (sample_trace s pending ++ count_trace s) (ready s)
    (Defs.bind (run_hart_active index) after_active) /\
  Performs mem (ready s) (run_hart_active index) (row_result row) active_writes [row_bus row] n /\
  Performs mem (updated active_writes (ready s)) (after_active (row_result row)) false last_writes [] j /\
  row_writes row = opening ++ active_writes ++ last_writes /\
  row_count row = ((if pending then 12 else 14) + (n + j))%nat.

Lemma call_performs mem index pending s row : Call mem index pending s row ->
  Performs mem s (try_step index false) false (row_writes row) [row_bus row] (row_count row).
Proof.
  intros (ws & vs & n & j & O & A & L & -> & ->).
  pose proof (performs_after _ _ _ _ _ _ _ _ _ _ O (performs_bind _ _ _ _ _ _ _ _ _ _ _ _ A L)) as H.
  rewrite List.app_nil_r in H. destruct pending; exact H.
Qed.

(* K0.6 states this for a pending timer only. *)
Lemma opens mem b s p a machine mpie index : At b s p a machine mpie ->
  Prefix mem s (try_step index false) (sample_trace s p ++ count_trace s) (ready s)
    (Defs.bind (run_hart_active index) after_active).
Proof.
  intro S. pose proof (at_privilege _ _ _ _ _ _ S) as P. pose proof (count_unfiltered _ _ (fixed _ _ _ _ _ _ S)) as F.
  at_facts S. refine (prefix_pair (sampled mem s p _ _ _) _ _ _ _ _ _); [assumption .. |].
  unfold count_trace, at_reg, ready, rsample. rewrite P, F.
  do 3 (eapply prefix_read; [through_writes |]). eapply prefix_write; [destruct machine; reflexivity |].
  eapply prefix_read; [through_writes |]. apply prefix_here.
Qed.

(* The two ways a call here can end. A retiring instruction commits its own
   writes and the count. A User ECALL enters the handler and is not counted. *)
Definition retiring a next (machine : bool) w inst own target (count : bv 64) n : Row :=
  {| row_pc := a; row_word := w; row_result := Step_Execute (Retire_Success tt, info machine w inst);
     row_writes := opening ++ (put_reg nextPC (Z_to_bv 64 next) :: own) ++
       [put_reg PC (Z_to_bv 64 target); put_reg minstret count; put_reg written_event_index None];
     row_count := n |}.
Definition call_word := 0x00000073.
Definition trapping a next vector old : Row :=
  {| row_pc := a; row_word := call_word;
     row_result := Step_Execute (Trap (User, case_context EcallCase false, Z_to_bv 64 a),
       info false call_word (ECALL tt));
     row_writes := opening ++ [put_reg nextPC (Z_to_bv 64 next)] ++
       save_writes EcallCase old (Z_to_bv 64 a) false false false false ++
       [put_reg nextPC (Z_to_bv 64 vector); put_reg PC (Z_to_bv 64 vector); put_reg written_event_index None];
     row_count := 87 |}.

Lemma retires_call mem b s p a next machine mpie w inst own target count index n total :
  At b s p a machine mpie -> Inside b a machine -> Encodes w inst -> read_le32 mem a = w -> next = a + 4 ->
  let r := updated [put_reg nextPC (Z_to_bv 64 next)] (ready s) in
  Performs mem r (execute inst) (Retire_Success tt) own [] n ->
  let t := updated own r in
  register_lookup hart_state t = HART_ACTIVE tt -> register_lookup minstret_increment t = true ->
  register_lookup written_trigger_index t = None -> register_lookup nextPC t = Z_to_bv 64 target ->
  successor (register_lookup minstret t) = count ->
  total = ((if p then 22 else 24) + ((if machine then 110 else 34) + n))%nat ->
  Call mem index p s (retiring a next machine w inst own target count total).
Proof.
  intros S I E L N r Ex t H1 H2 H3 H4 <- ->. do 4 eexists.
  split; [exact (opens mem b s p a machine mpie index S) |].
  split; [exact (active mem b (ready s) true a next machine mpie w inst _ index own n (at_ready _ _ _ _ _ _ S)
    I E L N Ex Logic.I) |].
  split; [exact (retires mem t (destination machine) machine (Z_to_bv 32 w) inst _ _ H1 H2 H3 H4 eq_refl) |].
  split; [reflexivity | destruct p, machine; cbn; lia].
Qed.

Lemma ecall_encodes : Encodes call_word (ECALL tt).
Proof. constructor; vm_compute; repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal]. Qed.

Lemma traps_call mem b s a next mpie old index :
  At b s true a false mpie -> Inside b a false -> read_le32 mem a = call_word -> next = a + 4 ->
  register_lookup mcause s = old -> Call mem index true s (trapping a next (b + 4) old).
Proof.
  intros S I L N <-. pose proof (at_ready _ _ _ _ _ _ S) as Q. pose proof I as ((D & Lo & Hi) & _).
  set (r := updated [put_reg nextPC (Z_to_bv 64 next)] (ready s)).
  assert (At b r true a false mpie) as T by (at_facts S; constructor; [constructor|..]; unfold r; through_writes).
  assert (register_lookup PC r = Z_to_bv 64 a /\ register_lookup cur_privilege r = User) as [P V] by (split; apply T).
  assert (Trappable r false mpie false false false) as Y.
  { constructor; [apply T .. |]. rewrite (trap_vector _ _ (fixed _ _ _ _ _ _ T)).
    rewrite word_value by (unfold Word; lia). Z.to_euclidean_division_equations; lia. }
  pose proof (saved_values false mpie false false false mem r Y) as [Ex Sv]. rewrite P in Ex, Sv.
  do 4 eexists. split; [exact (opens mem b s true a false mpie index S) |].
  split; [exact (active mem b (ready s) true a next false mpie call_word (ECALL tt) _ index [] 3 Q I
    ecall_encodes L N Ex Logic.I) |].
  split; [|split; reflexivity].
  assert (register_lookup mtvec r = Z_to_bv 64 (b + 4) /\ register_lookup mcause r = register_lookup mcause s /\
    register_lookup hart_state r = HART_ACTIVE tt /\ register_lookup written_trigger_index r = None)
    as (X1 & X2 & X3 & X4) by (split; [apply T | split; [unfold r; through_writes | split; apply T]]).
  rewrite X1, X2 in Sv.
  eapply performs_as; [refine (performs_nested _ _ _ _ _ _ _ _ _ _ _ _ _
    (performs_bind _ _ _ _ _ _ _ _ _ _ _ _ Sv _) _) | | | |].
  - eapply performs_write; [reflexivity | apply performs_done; reflexivity].
  - unfold save_writes. cbn [updated List.fold_left List.app projT1 projT2 put_reg].
    do 2 (eapply performs_read; [through_writes |]). eapply performs_write; [reflexivity |].
    eapply performs_read; [through_writes |]. eapply performs_write; [reflexivity |].
    eapply performs_read; [through_writes |]. apply performs_done. reflexivity.
  - reflexivity.
  - rewrite <- List.app_assoc. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* Calls in sequence, each from the exact state the last one left. *)
Fixpoint after rows s : regstate :=
  match rows with [] => s | row :: rest => after rest (updated (row_writes row) s) end.
Fixpoint Calls mem index pending s rows : Prop :=
  match rows with
  | [] => True
  | row :: rest => Call mem index pending s row /\ Calls mem (index + 1) true (updated (row_writes row) s) rest
  end.
Fixpoint calls index n : M (list bool) :=
  match n with
  | O => returnM []
  | S m => Defs.bind (try_step index false) (fun r =>
      Defs.bind (calls (index + 1) m) (fun rest => returnM (r :: rest)))
  end.
Definition all_writes rows := List.concat (map row_writes rows).
Definition all_counts rows := List.list_sum (map row_count rows).

Lemma after_updated rows s : after rows s = updated (all_writes rows) s.
Proof.
  revert s. induction rows as [|row rest IH]; intro s; [reflexivity |].
  cbn [after]. unfold all_writes. cbn [map List.concat]. rewrite updated_app. apply IH.
Qed.
Lemma after_app rows rest s : after (rows ++ rest) s = after rest (after rows s).
Proof. revert s. induction rows as [|row more IH]; intro s; [reflexivity | apply IH]. Qed.
Lemma calls_app mem rows rest : forall index p s,
  Calls mem index p s rows -> rows <> [] ->
  Calls mem (index + Z.of_nat (List.length rows)) true (after rows s) rest ->
  Calls mem index p s (rows ++ rest).
Proof.
  induction rows as [|row more IH]; intros index p s C N R; [contradiction |].
  destruct C as [C D]. split; [exact C |]. destruct more as [|next more].
  - exact R.
  - apply IH; [exact D | discriminate |].
    replace (index + 1 + Z.of_nat (List.length (next :: more))) with
      (index + Z.of_nat (List.length (row :: next :: more))) by (cbn [List.length]; lia). exact R.
Qed.
Lemma calls_finish mem rows : forall index p s, Calls mem index p s rows ->
  Finished mem s (calls index (List.length rows)) (map (fun _ => false) rows) (after rows s)
    (all_writes rows) (map row_bus rows) (all_counts rows).
Proof.
  intros index p s C. rewrite after_updated. apply performs_finished. revert index p s C.
  induction rows as [|row rest IH]; intros index p s C; [apply performs_done; reflexivity |].
  destruct C as [C R]. eapply performs_as.
  - refine (performs_bind _ _ _ _ _ _ _ _ _ _ _ _ (call_performs _ _ _ _ _ C)
      (performs_bind _ _ _ _ _ _ _ _ _ _ _ _ (IH _ _ _ R) _)). apply performs_done. reflexivity.
  - reflexivity.
  - unfold all_writes. cbn [map List.concat]. rewrite List.app_nil_r. reflexivity.
  - rewrite List.app_nil_r. reflexivity.
  - unfold all_counts. cbn [map List.list_sum List.fold_right]. rewrite Nat.add_0_r. reflexivity.
Qed.

Print Assumptions inside.
Print Assumptions word_value.
Print Assumptions uint_word.
Print Assumptions add_word.
Print Assumptions sub_word.
Print Assumptions extend_word.
Print Assumptions extend_bits.
Print Assumptions aligned_word.
Print Assumptions low_bit.
Print Assumptions subset_word.
Print Assumptions ram_region.
Print Assumptions fetchable.
Print Assumptions split_bit.
Print Assumptions window.
Print Assumptions window_side.
Print Assumptions at_ready.
Print Assumptions fetches.
Print Assumptions user_site.
Print Assumptions performs_lift.
Print Assumptions performs_as.
Print Assumptions reentrant.
Print Assumptions active.
Print Assumptions call_performs.
Print Assumptions opens.
Print Assumptions retires_call.
Print Assumptions ecall_encodes.
Print Assumptions traps_call.
Print Assumptions after_updated.
Print Assumptions after_app.
Print Assumptions calls_app.
Print Assumptions calls_finish.
