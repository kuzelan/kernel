(* K1.8. The routine that programs one slot, for each of the 16 slots and at every base. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K11 Require Import Shared.
From K1 Require Import Representable Encoder Decoder Rights Readback Slots Masked Unlocked Packed Code.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The integer instructions. *)
Lemma does_byte_mask mem s : exists n, Serves mem s (execute (ITYPE (Z_to_bv 12 255, xreg 0, xreg 5, ADDI)))
  (Retire_Success tt)
  [put_reg x5 (Z_to_bv 64 255)] [] n.
Proof. eexists. eapply serves_write; [apply bv_eq; reflexivity | all_done]. Qed.
Lemma does_shift_mask mem s i : 0 <= i < 16 -> register_lookup x5 s = Z_to_bv 64 255 ->
  exists n, Serves mem s (execute (SHIFTIOP (Z_to_bv 6 (8 * (i mod 8)), xreg 5, xreg 5, SLLI))) (Retire_Success tt)
    [put_reg x5 (lane_word (i mod 8) 255)] [] n.
Proof.
  intros I X. each_slot i I; eexists; (reads_any; eapply serves_write;
    [apply bv_eq; vm_compute; reflexivity | all_done]).
Qed.
Lemma does_shift_byte mem s i (c : mword 8) : 0 <= i < 16 -> register_lookup x11 s = Z_to_bv 64 (bv_unsigned c) ->
  exists n, Serves mem s (execute (SHIFTIOP (Z_to_bv 6 (8 * (i mod 8)), xreg 11, xreg 6, SLLI))) (Retire_Success tt)
    [put_reg x6 (lane_word (i mod 8) (bv_unsigned c))] [] n.
Proof.
  intros I X. eexists. reads_any. eapply serves_write; [| all_done]. destruct (placed_in i I) as (_ & K & _). clear I.
  set (k := i mod 8) in *.
  pose proof (bv_unsigned_in_range _ c) as R. change (bv_modulus _) with (2 ^ 8) in R.
  assert (E : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  apply bv_eq. rewrite lane_word_value by exact K.
  transitivity (bv_unsigned (bv_shiftl (Z_to_bv 64 (bv_unsigned c)) (Z_to_bv 64 (8 * k)))).
  - repeat destruct E as [-> | E]; [.. | rewrite E]; reflexivity.
  - rewrite bv_shiftl_unsigned, word_value by (unfold Word; lia).
    replace (bv_unsigned (Z_to_bv 64 (8 * k))) with (8 * k) by (symmetry; apply word_value; unfold Word; lia).
    rewrite Z.shiftl_mul_pow2 by lia. pose proof (lane_word_value k c K) as V. rewrite <- V. apply bv_wrap_bv_unsigned.
Qed.
Lemma does_keep_byte mem s i w f : 0 <= i < 16 -> register_lookup x7 s = w -> Packs w f ->
  register_lookup x5 s = lane_word (i mod 8) 255 ->
  exists n, Serves mem s (execute (RTYPE (xreg 5, xreg 7, xreg 7, AND))) (Retire_Success tt)
    [put_reg x7 (lane_word (i mod 8) (bv_unsigned (f (i mod 8))))] [] n.
Proof.
  intros I W P X. destruct (placed_in i I) as (_ & K & _). eexists. do 2 reads_any. eapply serves_write; [| all_done].
  exact (lane_kept w f (i mod 8) K P).
Qed.
(* Go on if the two values are the same, and otherwise jump by o. *)
Lemma does_compare mem s a o (x y : bv 64) rs : InRam (a + o) ->
  (o = 16 /\ rs = 6 /\ register_lookup x6 s = y \/ o = 8 /\ rs = 10 /\ register_lookup x10 s = y) ->
  register_lookup PC s = Z_to_bv 64 a -> register_lookup x7 s = x ->
  exists n, Serves mem s (execute (BTYPE (Z_to_bv 13 o, xreg rs, xreg 7, BNE))) (Retire_Success tt)
    (if decide (x = y) then [] else [put_reg nextPC (Z_to_bv 64 (a + o))]) [] n.
Proof.
  intros R C P X. set (ending := if neq_vec (n := 64) x y then Defs.bind (Defs.read_reg PC) (fun pc : mword 64 =>
    jump_to (add_vec pc (sign_extend' (n := 13) 64 (Z_to_bv 13 o)))) else Ret (Retire_Success tt)).
  assert (exists n, Serves mem s ending (Retire_Success tt)
    (if decide (x = y) then [] else [put_reg nextPC (Z_to_bv 64 (a + o))]) [] n) as [n T].
  { unfold ending. change (neq_vec (n := 64) x y) with (negb (bool_decide (x = y))).
    destruct (decide (x = y)) as [D | D].
    - rewrite bool_decide_true by exact D. exists 0%nat. all_done.
    - rewrite bool_decide_false by exact D. exists 2%nat. reads_any. apply performs_serves.
      apply (jump_performs mem s (a + o)); [exact R |]. destruct C as [(-> & _) | (-> & _)]; exact (add_word a _). }
  destruct C as [(-> & -> & Y) | (-> & -> & Y)]; eexists; do 2 reads_any; exact T.
Qed.
(* The caller's address is a multiple of 4 and may lie anywhere. *)
Lemma aligned_bits r j : Word r -> r mod 4 = 0 -> j = 0 \/ j = 1 ->
  access_vec_dec (a := 64) (Z_to_bv 64 r) j = Z_to_bv 1 0.
Proof.
  intros V D [-> | ->]; apply bv_eq.
  1: change (bv_unsigned (bv_extract 0 1 (Z_to_bv 64 r)) = 0).
  2: change (bv_unsigned (bv_extract 1 1 (Z_to_bv 64 r)) = 0).
  all: rewrite bv_extract_unsigned, word_value, Z.shiftr_div_pow2 by first [exact V | discriminate].
  all: unfold bv_wrap; change (bv_modulus 1) with 2.
  1: change (2 ^ Z.of_N 0) with 1. 2: change (2 ^ Z.of_N 1) with 2.
  all: Z.to_euclidean_division_equations; lia.
Qed.
Lemma does_return mem s r : Word r -> r mod 4 = 0 -> register_lookup x1 s = Z_to_bv 64 r ->
  exists n, Serves mem s (execute (JALR (Z_to_bv 12 0, xreg 1, xreg 0))) (Retire_Success tt)
    [put_reg nextPC (Z_to_bv 64 r)] [] n.
Proof.
  intros V D X. set (t := update_vec_dec (add_vec (n := 64) (Z_to_bv 64 r) (sign_extend' (n := 12) 64 (Z_to_bv 12 0))) 0
    ('b"0")).
  assert (t = Z_to_bv 64 r) as T.
  { unfold t. replace (add_vec (n := 64) (Z_to_bv 64 r) (sign_extend' (n := 12) 64 (Z_to_bv 12 0))) with (Z_to_bv 64 r)
      by (symmetry; etransitivity; [exact (add_word r 0) | rewrite Z.add_0_r; reflexivity]).
    change (bv_concat 64 (bv_extract 1 63 (Z_to_bv 64 r)) (bv_concat 1 (Z_to_bv 1 0) (bv_extract 0 0 (Z_to_bv 64 r))) =
      Z_to_bv 64 r).
    apply bv_eq. rewrite !concat_sum by reflexivity. rewrite !bv_extract_unsigned, word_value,
      !Z.shiftr_div_pow2 by first [exact V | discriminate].
    unfold bv_wrap. change (bv_modulus 63) with (2 ^ 63). change (bv_modulus 0) with 1.
    change (bv_unsigned (Z_to_bv 1 0)) with 0.
    change (2 ^ Z.of_N 1) with 2. change (2 ^ Z.of_N 0) with 1. unfold Word in V.
    change (2 ^ 63) with 9223372036854775808. Z.to_euclidean_division_equations; lia. }
  assert (exists n, Serves mem s (jump_to t) (Retire_Success tt) [put_reg nextPC (Z_to_bv 64 r)] [] n) as [n J].
  { rewrite T. exists 1%nat. unfold jump_to. rewrite !(aligned_bits r) by auto. eapply serves_write;
      [reflexivity | all_done]. }
  eexists. eapply serves_as; [do 2 reads_any;
    restated (Defs.bind (jump_to t) (fun x => match x with Retire_Success tt => Ret (Retire_Success tt) | other =>
      returnM other end));
    within J; all_done | reflexivity ..].
Qed.

(* Calls in sequence, as a list of what each of them does: the address and the word that it fetches, which is its only
   access to memory, and its writes to the PMP registers. Each starts in Machine mode with MIE clear, at that address
   and from the state that the one before has left. Before the call number j the clock makes the writes clock j. *)
Fixpoint Follows (mem : ram) (clock : Z -> list update) (index : Z) (s : regstate)
    (calls : list (Z * Z * list update)) (final : Z) (t : regstate) : Prop :=
  match calls with
  | [] => Masked s final /\ t = s
  | (a, w, pmp) :: rest => Masked s a /\ exists ws n, let s' := updated ws (updated (clock index) s) in
      Serves mem (updated (clock index) s) (try_step index false) false ws [bus_event a (Z_to_bv 32 w)] n /\
      filter of_pmp ws = pmp /\ (only_timer s -> only_timer s') /\ Follows mem clock (index + 1) s' rest final t
  end.
Lemma follows_app mem clock calls1 : forall calls2 index s middle t final u,
  Follows mem clock index s calls1 middle t -> Follows mem clock (index + Z.of_nat (length calls1)) t calls2 final u ->
  Follows mem clock index s (calls1 ++ calls2) final u.
Proof.
  induction calls1 as [| [[a w] pmp] rest IH]; intros calls2 index s middle t final u F G.
  - destruct F as [_ ->]. cbn [length] in G. rewrite Z.add_0_r in G. exact G.
  - destruct F as (M & ws & n & X & E & O & F). split; [exact M |]. exists ws, n. do 3 (split; [assumption |]).
    apply (IH _ _ _ middle t); [exact F |].
    replace (index + 1 + Z.of_nat (length rest)) with (index + Z.of_nat (length ((a, w, pmp) :: rest)))
      by (cbn [length]; lia).
    exact G.
Qed.

Lemma follows_last mem clock calls : forall index s final t, Follows mem clock index s calls final t -> Masked t final.
Proof.
  induction calls as [| [[a w] pmp] rest IH]; intros index s final t F; [destruct F as [F ->]; exact F |].
  destruct F as (_ & ws & n & _ & _ & _ & F). exact (IH _ _ _ _ F).
Qed.

(* What is known between two calls: s0 is the state at the start. *)
Record Midway (s0 s : regstate) (t0 t1 t2 : bv 64) (bytes : vec (mword 8) 64) (values : vec (mword 64) 64) : Prop := {
  midway_t0 : register_lookup x5 s = t0;
  midway_t1 : register_lookup x6 s = t1;
  midway_t2 : register_lookup x7 s = t2;
  midway_bytes : register_lookup pmpcfg_n s = bytes;
  midway_values : register_lookup pmpaddr_n s = values;
  midway_rest : frame s0 s (bookkept ++ touched)
}.
Lemma midway_start s : Midway s s (register_lookup x5 s) (register_lookup x6 s) (register_lookup x7 s)
  (register_lookup pmpcfg_n s) (register_lookup pmpaddr_n s).
Proof. constructor; try reflexivity. intros r _. reflexivity. Qed.
Lemma midway_kept s0 s u t0 t1 t2 bytes values : Midway s0 s t0 t1 t2 bytes values -> frame s u bookkept ->
  Midway s0 u t0 t1 t2 bytes values.
Proof.
  intros [A B C D E R] F. constructor; try (rewrite F by (cbn; intuition discriminate); assumption).
  intros r J. rewrite F by (intros J'; apply J, in_or_app; left; exact J'). exact (R r J).
Qed.
Lemma midway_same s0 u t0 t1 t2 bytes values (r : register) : Midway s0 u t0 t1 t2 bytes values ->
  ~ In r (bookkept ++ touched) -> register_lookup r u = register_lookup r s0.
Proof. intros V. apply V. Qed.
Definition slot_word (i : Z) (k : nat) : Z := fst (nth k (slot_code i) (0, jump_by 0)).
Lemma in_place b i k w inst : 0 <= i < 16 -> slot_base b -> nth_error (slot_code i) k = Some (w, inst) ->
  InRam (b + 4 * Z.of_nat k) /\ Encodes w inst.
Proof.
  intros I (D & L & H) N. split.
  - assert (k < 13)%nat by (change 13%nat with (length (slot_code i)); apply nth_error_Some; congruence).
    split; [lia |]. Z.to_euclidean_division_equations; lia.
  - exact (proj1 (Forall_forall _ _) (slot_encodes i I) (w, inst) (nth_error_In _ _ N)).
Qed.
(* One call at the word number k of the routine, and what comes after it. *)
Lemma follow_word mem clock index s0 s b i k t0 t1 t2 bytes values w inst own target rest final (P : regstate -> Prop) :
  nth_error (slot_code i) k = Some (w, inst) -> 0 <= i < 16 -> slot_base b -> (forall j, clocked (clock j)) ->
  Masked s (b + 4 * Z.of_nat k) -> Midway s0 s t0 t1 t2 bytes values ->
  read_le32 mem (b + 4 * Z.of_nat k) = w /\ may_fetch s (b + 4 * Z.of_nat k) ->
  (forall r, In r (map (@projT1 _ _) own) -> In r touched) ->
  (forall u, Midway s0 u t0 t1 t2 bytes values -> register_lookup PC u = Z_to_bv 64 (b + 4 * Z.of_nat k) ->
    exists n, Serves mem u (execute inst) (Retire_Success tt) own [] n) ->
  register_lookup nextPC (updated (put_reg nextPC (Z_to_bv 64 (b + 4 * Z.of_nat (Datatypes.S k))) :: own) s) =
    Z_to_bv 64 target ->
  (forall t, let e := updated own s in Masked t target ->
    Midway s0 t (register_lookup x5 e) (register_lookup x6 e) (register_lookup x7 e) (register_lookup pmpcfg_n e)
      (register_lookup pmpaddr_n e) ->
    exists u, Follows mem clock (index + 1) t rest final u /\ P u) ->
  exists u, Follows mem clock index s ((b + 4 * Z.of_nat k, w, filter of_pmp own) :: rest) final u /\ P u.
Proof.
  intros N I L Ck S V [W G] Ow Ex T K. destruct (in_place b i k w inst I L N) as [R E].
  destruct (masked_call mem s (b + 4 * Z.of_nat k) w inst index own target (clock index) S R E W G (Ck index) Ow)
    as (ws & n & X & Fi & F & M & Ti).
  { intros u F Pc _. exact (Ex u (midway_kept _ _ _ _ _ _ _ _ V F) Pc). }
  { replace (b + 4 * Z.of_nat k + 4) with (b + 4 * Z.of_nat (Datatypes.S k)) by lia. exact T. }
  destruct (K (updated ws (updated (clock index) s)) M) as (u & Fo & Pu).
  - apply (midway_kept _ (updated own s)); [| exact F]. constructor; try reflexivity.
    intros r J. rewrite updated_elsewhere; [exact (midway_rest _ _ _ _ _ _ _ V r J) |].
    intros J'. apply J, in_or_app. right. exact (Ow r J').
  - exists u. split; [| exact Pu]. split; [exact S |]. exists ws, n. exact (conj X (conj Fi (conj Ti Fo))).
Qed.

(* Tactics for the calls. *)
Local Ltac lookups := cbn [updated List.fold_left projT1 projT2 put_reg];
  repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity].
Local Ltac lookups_in V := cbn [updated List.fold_left projT1 projT2 put_reg] in V;
  repeat first [rewrite register_lookup_set in V | rewrite irrelevant_register_set in V by reflexivity].
Local Ltac kept_same V r := rewrite (midway_same _ _ _ _ _ _ _ r V) by (cbn; intuition discriminate).
Local Ltac in_terms V W := rewrite ?(midway_t0 _ _ _ _ _ _ _ V), ?(midway_t1 _ _ _ _ _ _ _ V),
  ?(midway_t2 _ _ _ _ _ _ _ V),
  ?(midway_bytes _ _ _ _ _ _ _ V), ?(midway_values _ _ _ _ _ _ _ V) in W.
(* The word number k, whose instruction makes the writes own. What remains: the fetch, the instruction, the next address
   and what comes after it. *)
Local Ltac at_word k own V := lazymatch type of V with Midway ?s0 _ ?t0 ?t1 ?t2 ?bytes ?values =>
  eapply (follow_word _ _ _ s0 _ _ _ k t0 t1 t2 bytes values _ _ own);
    [reflexivity | eassumption | eassumption | eassumption | eassumption | exact V | | cbn; tauto | | |] end.

Lemma lane_word_same k (c d : mword 8) : 0 <= k < 8 -> lane_word k (bv_unsigned c) = lane_word k (bv_unsigned d) ->
  c = d.
Proof.
  intros K E. apply bv_eq. apply (f_equal bv_unsigned) in E. rewrite !lane_word_value in E by exact K.
  apply (Z.mul_reg_r _ _ (2 ^ (8 * k))); [lia | exact E].
Qed.

(* One of the two branches: it goes on if t2 is y, and otherwise to the last instruction. *)
Lemma follow_compare mem clock index s0 s b i k t0 t1 t2 bytes values y rest final (P : regstate -> Prop) :
  (k = 8%nat /\ t1 = y \/ k = 10%nat /\ register_lookup x10 s0 = y) ->
  0 <= i < 16 -> slot_base b -> (forall j, clocked (clock j)) ->
  Masked s (b + 4 * Z.of_nat k) -> Midway s0 s t0 t1 t2 bytes values ->
  read_le32 mem (b + 4 * Z.of_nat k) = slot_word i k /\ may_fetch s (b + 4 * Z.of_nat k) ->
  (forall t, Masked t (if decide (t2 = y) then b + 4 * Z.of_nat (Datatypes.S k) else b + 48) ->
    Midway s0 t t0 t1 t2 bytes values ->
    exists u, Follows mem clock (index + 1) t rest final u /\ P u) ->
  exists u, Follows mem clock index s ((b + 4 * Z.of_nat k, slot_word i k, []) :: rest) final u /\ P u.
Proof.
  intros Y I L Ck S V G K.
  assert (R : InRam (b + 48)) by (destruct (in_place b i 12 _ _ I L eq_refl) as [R _];
    replace (b + 48) with (b + 4 * Z.of_nat 12) by lia; exact R).
  set (own := if decide (t2 = y) then [] else [put_reg nextPC (Z_to_bv 64 (b + 48))]).
  assert (exists inst, nth_error (slot_code i) k = Some (slot_word i k, inst) /\
    forall u, Midway s0 u t0 t1 t2 bytes values -> register_lookup PC u = Z_to_bv 64 (b + 4 * Z.of_nat k) ->
      exists n, Serves mem u (execute inst) (Retire_Success tt) own [] n) as (inst & N & Ex).
  { destruct Y as [[-> Y] | [-> Y]]; eexists; (split; [reflexivity |]); intros u U Pc; subst own.
    - replace (b + 48) with (b + 4 * Z.of_nat 8 + 16) in * by lia. apply does_compare; [exact R | | exact Pc | apply U].
      left. rewrite <- Y. repeat split. apply U.
    - replace (b + 48) with (b + 4 * Z.of_nat 10 + 8) in * by lia. apply does_compare; [exact R | | exact Pc | apply U].
      right. rewrite <- Y. repeat split. kept_same U (R_bitvector_64 x10). reflexivity. }
  change ((b + 4 * Z.of_nat k, slot_word i k, []) :: rest)
    with ((b + 4 * Z.of_nat k, slot_word i k, filter of_pmp []) :: rest).
  replace (filter of_pmp []) with (filter of_pmp own) by (unfold own; destruct (decide _); reflexivity).
  apply (follow_word mem clock index s0 s b i k t0 t1 t2 bytes values _ inst own
    (if decide (t2 = y) then b + 4 * Z.of_nat (Datatypes.S k) else b + 48));
    try assumption.
  - unfold own. destruct (decide _); cbn; tauto.
  - unfold own. destruct (decide _); lookups; reflexivity.
  - intros t e M W. apply K; [exact M |]. revert W. subst e. unfold own. destruct (decide _); intros W; lookups_in W;
      in_terms V W; exact W.
Qed.

(* The five instructions after the writes: they read the slot back and compare it. This part does not ask who wrote the
   slot. It holds for every contents of the PMP registers, locks included, that allow the fetches. *)
Definition slot_fetches (b i : Z) (from count : nat) : list (Z * Z * list update) :=
  map (fun k => (b + 4 * Z.of_nat k, slot_word i k, [])) (List.seq from count).
Theorem check_exact mem s b i (c : mword 8) (v : mword 64) clock index :
  0 <= i < 16 -> slot_base b -> Masked s (b + 24) -> register_lookup x5 s = lane_word (i mod 8) 255 ->
  register_lookup x6 s = lane_word (i mod 8) (bv_unsigned c) -> register_lookup x10 s = v ->
  (forall k, (6 <= k <= 10)%nat ->
    read_le32 mem (b + 4 * Z.of_nat k) = slot_word i k /\ may_fetch s (b + 4 * Z.of_nat k)) ->
  (forall j, clocked (clock j)) ->
  exists t, Follows mem clock index s (slot_fetches b i 6 (if decide (slot_byte s i = c) then 5 else 3))
      (if decide (slot_byte s i = c /\ slot_value s i = v) then b + 44 else b + 48) t /\
    frame s t (bookkept ++ [R_bitvector_64 x7]).
Proof.
  intros I L M X5 X6 X10 G Ck. destruct (placed_in i I) as (K2 & K8 & D).
  assert (Fe : forall k u, (6 <= k <= 10)%nat -> register_lookup pmpcfg_n u = register_lookup pmpcfg_n s ->
    register_lookup pmpaddr_n u = register_lookup pmpaddr_n s ->
    read_le32 mem (b + 4 * Z.of_nat k) = slot_word i k /\ may_fetch u (b + 4 * Z.of_nat k)).
  { intros k u Bk Ec Ea. destruct (G k Bk) as [Wk Gk]. split; [exact Wk |]. apply (fetch_same s u); assumption. }
  assert (V0 := midway_start s). rewrite X5, X6 in V0.
  assert (M6 : Masked s (b + 4 * Z.of_nat 6)) by (replace (b + 4 * Z.of_nat 6) with (b + 24) by lia; exact M).
  assert (End : forall t t2, Midway s t (lane_word (i mod 8) 255) (lane_word (i mod 8) (bv_unsigned c)) t2
    (register_lookup pmpcfg_n s) (register_lookup pmpaddr_n s) -> frame s t (bookkept ++ [R_bitvector_64 x7])).
  { intros t t2 [A5 A6 _ Ac Aa R] r J. rewrite <- X5 in A5. rewrite <- X6 in A6.
    destruct (in_dec (fun p q : register => decide (p = q)) r (bookkept ++ touched)) as [J' | J']; [| exact (R r J')].
    apply in_app_or in J' as [J' | J']; [exfalso; apply J, in_or_app; left; exact J' |].
    cbn in J'. repeat destruct J' as [<- | J']; try assumption; try contradiction; exfalso; apply J; cbn; tauto. }
  (* The byte. *)
  assert (Bytes : Packs (packed_bytes s (i / 8)) (fun j => slot_byte s (8 * (i / 8) + j)))
    by exact (proj1 (bytes_read mem s (i / 8) K2)).
  unfold slot_fetches.
  assert (Two : forall (rest : list (Z * Z * list update)) (final : Z) (P : regstate -> Prop),
    (forall t, Masked t (b + 4 * Z.of_nat 8) ->
      Midway s t (lane_word (i mod 8) 255) (lane_word (i mod 8) (bv_unsigned c))
        (lane_word (i mod 8) (bv_unsigned (slot_byte s i)))
        (register_lookup pmpcfg_n s) (register_lookup pmpaddr_n s) ->
      exists u, Follows mem clock (index + 2) t rest final u /\ P u) ->
    exists u, Follows mem clock index s (slot_fetches b i 6 2 ++ rest) final u /\ P u).
  { intros rest final P K. unfold slot_fetches. cbn [List.seq map List.app].
    at_word 6%nat [put_reg x7 (packed_bytes s (i / 8))] V0;
      [apply (Fe 6%nat s ltac:(lia)); reflexivity | | lookups; reflexivity |].
    { intros u V _. replace (packed_bytes s (i / 8)) with (packed_bytes u (i / 8)).
      2: { apply (packs_same _ _ _ (proj1 (bytes_read mem u (i / 8) K2))). eapply packs_ext; [| exact Bytes].
      intros j _. unfold slot_byte. rewrite (midway_bytes _ _ _ _ _ _ _ V). reflexivity. }
      apply does_get_bytes; [exact I |]. kept_same V (R_Privilege cur_privilege). apply M. }
    intros s1 e M1 V1. subst e. lookups_in V1. in_terms V0 V1.
    at_word 7%nat [put_reg x7 (lane_word (i mod 8) (bv_unsigned (slot_byte s i)))] V1;
      [apply (Fe 7%nat s1 ltac:(lia)); apply V1 | | lookups; reflexivity |].
    { intros u V _. replace (slot_byte s i) with (slot_byte s (8 * (i / 8) + i mod 8)) by (rewrite D; reflexivity).
      apply (does_keep_byte mem u i _ _ I (midway_t2 _ _ _ _ _ _ _ V) Bytes (midway_t0 _ _ _ _ _ _ _ V)). }
    intros s2 e M2 V2. subst e. lookups_in V2. in_terms V1 V2. replace (index + 1 + 1) with (index + 2) by lia.
    exact (K s2 M2 V2). }
  assert (Lb : lane_word (i mod 8) (bv_unsigned (slot_byte s i)) = lane_word (i mod 8) (bv_unsigned c) <->
    slot_byte s i = c)
    by (split; [apply lane_word_same; exact K8 | intros ->; reflexivity]).
  destruct (decide (slot_byte s i = c)) as [Eb | Nb].
  - change (map _ (List.seq 6 5)) with (slot_fetches b i 6 2 ++
      [(b + 4 * Z.of_nat 8, slot_word i 8, []); (b + 4 * Z.of_nat 9, slot_word i 9, []);
      (b + 4 * Z.of_nat 10, slot_word i 10, [])]).
    apply Two. intros s2 M2 V2. apply (follow_compare _ _ _ s _ b i 8 _ _ _ _ _ _ _ _ _
      (or_introl (conj eq_refl eq_refl)) I L Ck M2 V2);
      [apply (Fe 8%nat s2 ltac:(lia)); apply V2 |].
    intros s3 M3 V3. rewrite decide_True in M3 by (apply Lb; exact Eb).
    at_word 9%nat [put_reg x7 (slot_value s i)] V3; [apply (Fe 9%nat s3 ltac:(lia)); apply V3 | | lookups;
      reflexivity |].
    { intros u V _. replace (slot_value s i) with (slot_value u i)
        by (unfold slot_value; rewrite (midway_values _ _ _ _ _ _ _ V); reflexivity).
      apply does_get_address; [exact I |]. kept_same V (R_Privilege cur_privilege). apply M. }
    intros s4 e M4 V4. subst e. lookups_in V4. in_terms V3 V4.
    apply (follow_compare _ _ _ s _ b i 10 _ _ _ _ _ _ _ _ _ (or_intror (conj eq_refl X10)) I L Ck M4 V4);
      [apply (Fe 10%nat s4 ltac:(lia)); apply V4 |].
    intros s5 M5 V5. exists s5. split; [split; [| reflexivity] | exact (End s5 _ V5)].
    destruct (decide (slot_value s i = v)) as [Ev | Nv].
    + rewrite decide_True by tauto. replace (b + 44) with (b + 4 * Z.of_nat 11) by lia. rewrite decide_True in
        M5 by exact Ev. exact M5.
    + rewrite decide_False by tauto. rewrite decide_False in M5 by exact Nv. exact M5.
  - rewrite decide_False by tauto. change (map _ (List.seq 6 3))
      with (slot_fetches b i 6 2 ++ [(b + 4 * Z.of_nat 8, slot_word i 8, [])]).
    apply Two. intros s2 M2 V2. apply (follow_compare _ _ _ s _ b i 8 _ _ _ _ _ _ _ _ _
      (or_introl (conj eq_refl eq_refl)) I L Ck M2 V2);
      [apply (Fe 8%nat s2 ltac:(lia)); apply V2 |].
    intros s3 M3 V3. rewrite decide_False in M3 by (intros E; exact (Nb (proj1 Lb E))).
    exists s3. split; [split; [exact M3 | reflexivity] | exact (End s3 _ V3)].
Qed.

(* The entry conditions: at the base b, for the slot i, the byte c, the value v and the return address r. *)
Record Asked (mem : ram) (s : regstate) (b i : Z) (c : mword 8) (v : mword 64) (r : Z) : Prop := {
  asked_slot : 0 <= i < sys_pmp_count;
  asked_code : Code_at mem b i;
  asked_mode : Masked s b;
  asked_value : register_lookup x10 s = v /\ value_kept v;
  asked_byte : register_lookup x11 s = Z_to_bv 64 (bv_unsigned c) /\ legal_config c = true;
  asked_return : register_lookup x1 s = Z_to_bv 64 r /\ Word r /\ r mod 4 = 0;
  asked_unlocked : unlocked s;
  asked_after : i = 15 -> pmpTORLocked (slot_byte s 16) = false;
  asked_neighbours : neighbours_settled s i
}.
(* The registers with the slot off, with its new address and with its new byte. *)
Definition bytes_off s i := vec_update_dec (register_lookup pmpcfg_n s) i (Z_to_bv 8 0).
Definition bytes_on s i c := vec_update_dec (register_lookup pmpcfg_n s) i c.
Definition values_new s i v := vec_update_dec (register_lookup pmpaddr_n s) i v.
(* The writes to the PMP registers in order, by call. *)
Definition slot_writes s i c v : list (list update) :=
  let k := i mod 8 in
  [[]; []; []; lane_writes k (register_lookup pmpcfg_n s) (bytes_off s i); [put_reg pmpaddr_n (values_new s i v)];
   lane_writes k (bytes_off s i) (bytes_on s i c); []; []; []; []; []; []].
Definition slot_calls s b i c v : list (Z * Z * list update) :=
  map (fun '(k, pmp) => (b + 4 * Z.of_nat k, slot_word i k, pmp)) (List.combine (List.seq 0 12) (slot_writes s i c v)).

Lemma lanes_are k old new w : In w (lane_writes k old new) -> projT1 w = R_vector_64_bitvector_8 pmpcfg_n.
Proof. unfold lane_writes. intros J. apply in_app_or in J as [J | J]; apply repeat_spec in J as ->; reflexivity. Qed.
Lemma lanes_filter k old new : filter of_pmp (lane_writes k old new) = lane_writes k old new.
Proof.
  apply forallb_filter_id, forallb_forall. intros w J. unfold of_pmp. rewrite (lanes_are _ _ _ _ J). reflexivity.
Qed.
Lemma lanes_touch k old new r : In r (map (@projT1 _ _) (lane_writes k old new)) ->
  r = R_vector_64_bitvector_8 pmpcfg_n.
Proof. intros J. apply in_map_iff in J as (w & <- & J). exact (lanes_are k old new w J). Qed.
Lemma lanes_stored k old new s : 0 <= k < 8 -> register_lookup pmpcfg_n (updated (lane_writes k old new) s) = new.
Proof.
  intros K. unfold lane_writes. replace (Z.to_nat (8 - k)) with (Z.to_nat (7 - k) + 1)%nat by lia.
  rewrite List.repeat_app, !updated_app. apply register_lookup_set.
Qed.
(* A call that changes the bytes from old to new by writing each lane. *)
Lemma follow_lanes mem clock index s0 s b i k old new inst t0 t1 t2 values rest final (P : regstate -> Prop) :
  nth_error (slot_code i) k = Some (slot_word i k, inst) ->
  0 <= i < 16 -> slot_base b -> (forall j, clocked (clock j)) ->
  Masked s (b + 4 * Z.of_nat k) -> Midway s0 s t0 t1 t2 old values ->
  read_le32 mem (b + 4 * Z.of_nat k) = slot_word i k /\ may_fetch s (b + 4 * Z.of_nat k) ->
  (forall u, Midway s0 u t0 t1 t2 old values -> exists n,
    Serves mem u (execute inst) (Retire_Success tt) (lane_writes (i mod 8) old new) [] n) ->
  (forall t, Masked t (b + 4 * Z.of_nat (Datatypes.S k)) -> Midway s0 t t0 t1 t2 new values ->
    exists u, Follows mem clock (index + 1) t rest final u /\ P u) ->
  exists u, Follows mem clock index s ((b + 4 * Z.of_nat k, slot_word i k, lane_writes (i mod 8) old new) :: rest) final
    u /\ P u.
Proof.
  intros N I L Ck S V G Ex K. destruct (placed_in i I) as (_ & K8 & _). rewrite <- (lanes_filter (i mod 8) old new).
  apply (follow_word mem clock index s0 s b i k t0 t1 t2 old values _ inst _ (b + 4 * Z.of_nat (Datatypes.S k)));
    try assumption.
  - intros r J. rewrite (lanes_touch _ _ _ _ J). cbn. tauto.
  - intros u U _. exact (Ex u U).
  - cbn [updated List.fold_left]. rewrite updated_elsewhere by (intros J; apply lanes_touch in J; discriminate).
    apply register_lookup_set.
  - intros t e M W. subst e. apply K; [exact M |]. rewrite lanes_stored in W by exact K8.
    repeat rewrite updated_elsewhere in W by (intros J; apply lanes_touch in J; discriminate). in_terms V W. exact W.
Qed.
Lemma byte_settled c : legal_config c = true -> pmpWriteCfg (Z_to_bv 8 0) c = Ret c /\ pmpLocked c = false.
Proof.
  intros L. split; [apply legal_stored; [reflexivity | exact L] | exact (proj1 (legal_mode c L))].
Qed.
Lemma entry_twice {T n} `{Inhabited T} (v : vec T n) i x y : 0 <= i < n ->
  vec_update_dec (vec_update_dec v i x) i y = vec_update_dec v i y.
Proof.
  intros I. apply same_entries. intros j J. rewrite !entry_after by assumption. destruct (j =? i); reflexivity.
Qed.
(* Without a lock every word of the routine can be fetched. *)
Lemma unlocked_word mem b i : 0 <= i < 16 -> Code_at mem b i -> forall k w inst s,
  nth_error (slot_code i) k = Some (w, inst) -> unlocked s ->
  read_le32 mem (b + 4 * Z.of_nat k) = w /\ may_fetch s (b + 4 * Z.of_nat k).
Proof.
  intros I [L W] k w inst s E U. split; [exact (W k w inst E) |].
  exact (unlocked_fetch _ _ (proj1 (in_place b i k w inst I L E)) U).
Qed.
(* The first six instructions. *)
Lemma sets_slot mem s b i c v r clock index : Asked mem s b i c v r -> (forall j, clocked (clock j)) ->
  exists t, Follows mem clock index s (firstn 6 (slot_calls s b i c v)) (b + 4 * Z.of_nat 6) t /\
    Midway s t (lane_word (i mod 8) 255) (lane_word (i mod 8) (bv_unsigned c)) (register_lookup x7 s) (bytes_on s i c)
      (values_new s i v).
Proof.
  intros [I [L Lw] M [V Kv] [C Lc] _ U A N] Ck. change sys_pmp_count with 16 in I.
  pose proof (unlocked_word mem b i I (conj L Lw)) as Rm.
  assert (Un : forall u v0, register_lookup pmpcfg_n u = v0 ->
    (forall j, 0 <= j < 16 -> pmpLocked (vec_access_dec v0 j) = false) -> unlocked u)
    by (intros u v0 <- H; exact H).
  assert (H1 : forall j, 0 <= j < 16 -> pmpLocked (vec_access_dec (bytes_off s i) j) = false)
    by (intros j J; unfold bytes_off; rewrite entry_after by lia; destruct (j =? i); [reflexivity | exact (U j J)]).
  pose proof (byte_settled c Lc) as (Sc & Lc'). destruct (placed_in i I) as (K2 & K8 & D).
  assert (V0 := midway_start s). assert (M0 : Masked s (b + 4 * Z.of_nat 0))
    by (replace (b + 4 * Z.of_nat 0) with b by lia; exact M).
  unfold slot_calls. cbn [List.seq List.combine slot_writes map firstn].
  at_word 0%nat [put_reg x5 (Z_to_bv 64 255)] V0; [exact (Rm 0%nat _ _ s eq_refl U) | intros; apply does_byte_mask |
    lookups; reflexivity |].
  intros s1 e M1 V1. subst e. lookups_in V1.
  at_word 1%nat [put_reg x5 (lane_word (i mod 8) 255)] V1;
    [exact (Rm 1%nat _ _ s1 eq_refl (Un _ _ (midway_bytes _ _ _ _ _ _ _ V1) U)) | | lookups; reflexivity |].
  { intros u W _. apply does_shift_mask; [exact I | apply W]. }
  intros s2 e M2 V2. subst e. lookups_in V2. in_terms V1 V2.
  at_word 2%nat [put_reg x6 (lane_word (i mod 8) (bv_unsigned c))] V2;
    [exact (Rm 2%nat _ _ s2 eq_refl (Un _ _ (midway_bytes _ _ _ _ _ _ _ V2) U)) | | lookups; reflexivity |].
  { intros u W _. apply does_shift_byte; [exact I |]. kept_same W (R_bitvector_64 x11). exact C. }
  intros s3 e M3 V3. subst e. lookups_in V3. in_terms V2 V3.
  eapply follow_lanes; [reflexivity | exact I | exact L | exact Ck | exact M3 | exact V3 |
    exact (Rm 3%nat _ _ s3 eq_refl (Un _ _ (midway_bytes _ _ _ _ _ _ _ V3) U)) | |].
  { intros u W. unfold bytes_off. rewrite <- (midway_bytes _ _ _ _ _ _ _ W).
    assert (Eb : forall j, slot_byte u j = slot_byte s j)
      by (intros j; unfold slot_byte; rewrite (midway_bytes _ _ _ _ _ _ _ W); reflexivity).
    apply does_switch_off; [exact I | kept_same W (R_Privilege cur_privilege); apply M | apply W | rewrite Eb;
      exact (U i I) |].
    intros j J Dj. rewrite Eb. exact (N j J Dj). }
  intros s4 M4 V4.
  at_word 4%nat [put_reg pmpaddr_n (values_new s i v)] V4;
    [exact (Rm 4%nat _ _ s4 eq_refl (Un _ _ (midway_bytes _ _ _ _ _ _ _ V4) H1)) | | lookups; reflexivity |].
  { intros u W _. unfold values_new. rewrite <- (midway_values _ _ _ _ _ _ _ W).
    apply does_put_address; [exact I | kept_same W (R_Privilege cur_privilege); apply M |
      kept_same W (R_bitvector_64 x10); exact V | | | exact Kv].
    all: unfold slot_byte; rewrite (midway_bytes _ _ _ _ _ _ _ W).
    - exact (H1 i I).
    - destruct (Z.eq_dec i 15) as [E | E].
      + unfold bytes_off. rewrite entry_after by lia. replace (i + 1 =? i) with false by lia.
        replace (i + 1) with 16 by lia. exact (A E).
      + pose proof (H1 (i + 1) ltac:(lia)) as Lf. unfold pmpTORLocked. unfold pmpLocked in Lf.
        rewrite Lf. reflexivity. }
  intros s5 e M5 V5. subst e. lookups_in V5. in_terms V4 V5.
  eapply follow_lanes; [reflexivity | exact I | exact L | exact Ck | exact M5 | exact V5 |
    exact (Rm 5%nat _ _ s5 eq_refl (Un _ _ (midway_bytes _ _ _ _ _ _ _ V5) H1)) | |].
  { intros u W. replace (bytes_on s i c) with (vec_update_dec (register_lookup pmpcfg_n u) i c)
      by (rewrite (midway_bytes _ _ _ _ _ _ _ W); apply entry_twice; lia).
    rewrite <- (midway_bytes _ _ _ _ _ _ _ W).
    assert (Eb : forall j, 0 <= j < 16 -> slot_byte u j = if j =? i then Z_to_bv 8 0 else slot_byte s j)
      by (intros j J; unfold slot_byte; rewrite (midway_bytes _ _ _ _ _ _ _ W); apply entry_after; lia).
    apply does_switch_on; [exact I | kept_same W (R_Privilege cur_privilege); apply M | apply W | rewrite Eb,
      Z.eqb_refl by exact I; reflexivity | | exact Sc].
    intros j J Dj. rewrite Eb by lia. replace (8 * (i / 8) + j =? i) with false by lia. exact (N j J Dj). }
  intros s6 M6 V6. exists s6. split; [split; [exact M6 | reflexivity] | exact V6].
Qed.
(* The twelve instructions: each fetch, each write to the PMP registers, the return and the final state. *)
Theorem slot_programmed mem s b i c v r clock index : Asked mem s b i c v r -> (forall j, clocked (clock j)) ->
  exists t, Follows mem clock index s (slot_calls s b i c v) r t /\
    register_lookup pmpcfg_n t = bytes_on s i c /\ register_lookup pmpaddr_n t = values_new s i v /\
    frame s t (bookkept ++ touched).
Proof.
  intros A Ck. destruct (sets_slot mem s b i c v r clock index A Ck) as (s6 & F6 & V6).
  destruct A as [I [L Lw] M [V Kv] [C Lc] (R & Wr & Dr) U A N]. change sys_pmp_count with 16 in I.
  assert (B6 : slot_byte s6 i = c) by (unfold slot_byte; rewrite (midway_bytes _ _ _ _ _ _ _ V6); unfold bytes_on;
    rewrite entry_after, Z.eqb_refl by lia; reflexivity).
  assert (A6 : slot_value s6 i = v) by (unfold slot_value; rewrite (midway_values _ _ _ _ _ _ _ V6); unfold values_new;
    rewrite entry_after, Z.eqb_refl by lia; reflexivity).
  assert (U6 : unlocked s6).
  { intros j J. change sys_pmp_count with 16 in J. unfold slot_byte. rewrite (midway_bytes _ _ _ _ _ _ _ V6).
    unfold bytes_on. rewrite entry_after by lia. destruct (j =? i);
      [exact (proj2 (byte_settled c Lc)) | exact (U j J)]. }
  assert (M6 : Masked s6 (b + 24)).
  { replace (b + 24) with (b + 4 * Z.of_nat 6) by lia. exact (follows_last _ _ _ _ _ _ _ F6). }
  pose proof (unlocked_word mem b i I (conj L Lw)) as Rm.
  assert (Five : forall k, (6 <= k <= 10)%nat ->
    read_le32 mem (b + 4 * Z.of_nat k) = slot_word i k /\ may_fetch s6 (b + 4 * Z.of_nat k)).
  { intros k Bk. assert (E : k = 6%nat \/ k = 7%nat \/ k = 8%nat \/ k = 9%nat \/ k = 10%nat) by lia.
    repeat destruct E as [-> | E]; [.. | subst k]; (eapply Rm; [reflexivity | exact U6]). }
  destruct (check_exact mem s6 b i c v clock (index + 6) I L M6 (midway_t0 _ _ _ _ _ _ _ V6)
    (midway_t1 _ _ _ _ _ _ _ V6)
    ltac:(rewrite (midway_same _ _ _ _ _ _ _ (R_bitvector_64 x10) V6) by (cbn; intuition discriminate); exact V)
    Five Ck) as (s11 & F11 & G).
  rewrite decide_True in F11 by exact B6. rewrite decide_True in F11 by tauto.
  assert (V11 : Midway s s11 (register_lookup x5 s11) (register_lookup x6 s11) (register_lookup x7 s11) (bytes_on s i c)
    (values_new s i v)).
  { constructor; try reflexivity.
    - rewrite (G (R_vector_64_bitvector_8 pmpcfg_n)) by (cbn; intuition discriminate). apply V6.
    - rewrite (G (R_vector_64_bitvector_64 pmpaddr_n)) by (cbn; intuition discriminate). apply V6.
    - intros q J. rewrite G; [exact (midway_rest _ _ _ _ _ _ _ V6 q J) |].
      intros J'. apply J. apply in_app_or in J' as [J' | [<- | []]]; apply in_or_app;
        [left; exact J' | right; cbn; tauto]. }
  assert (exists t, Follows mem clock (index + 11) s11 [(b + 44, slot_word i 11, [])] r t /\
    register_lookup pmpcfg_n t = bytes_on s i c /\ register_lookup pmpaddr_n t = values_new s i v /\
      frame s t (bookkept ++ touched))
    as (t & Fr & E).
  { assert (M11 : Masked s11 (b + 4 * Z.of_nat 11)) by (replace (b + 4 * Z.of_nat 11) with (b + 44) by lia;
      exact (follows_last _ _ _ _ _ _ _ F11)).
    replace (b + 44) with (b + 4 * Z.of_nat 11) by lia.
    at_word 11%nat [put_reg nextPC (Z_to_bv 64 r)] V11.
    - apply (Rm 11%nat _ _ _ eq_refl). intros j J. unfold slot_byte. rewrite (midway_bytes _ _ _ _ _ _ _ V11),
        <- (midway_bytes _ _ _ _ _ _ _ V6). exact (U6 j J).
    - intros u W _. apply does_return; [exact Wr | exact Dr |]. kept_same W (R_bitvector_64 x1). exact R.
    - lookups. reflexivity.
    - intros t e M12 V12. subst e. lookups_in V12. in_terms V11 V12. exists t. split;
        [split; [exact M12 | reflexivity] |].
      split; [apply V12 | split; [apply V12 | apply V12]]. }
  exists t. split; [| exact E].
  change (slot_calls s b i c v) with (firstn 6 (slot_calls s b i c v) ++
    (slot_fetches b i 6 5 ++ [(b + 4 * Z.of_nat 11, slot_word i 11, [])])).
  apply (follows_app _ _ _ _ _ _ _ _ _ _ F6). change (Z.of_nat (length _)) with 6.
  apply (follows_app _ _ _ _ _ _ _ _ _ _ F11). change (Z.of_nat (length _)) with 5.
  replace (index + 6 + 5) with (index + 11) by lia.
  replace (b + 4 * Z.of_nat 11) with (b + 44) by lia. exact Fr.
Qed.
(* If the arguments are what K1.5 and K1.6 give for a role, a part and a region, the slot decodes to that setting. *)
Theorem slot_setting mem s b i role part e v r clock index : encode_region e = Some v ->
  Asked mem s b i (config_for role part) v r -> (forall j, clocked (clock j)) ->
  exists t, Follows mem clock index s (slot_calls s b i (config_for role part) v) r t /\
    decode_entry (slot_byte t i) (slot_value t i) = Some (setting_for role part e) /\
    (forall j, 0 <= j < 64 -> j <> i -> slot_byte t j = slot_byte s j /\ slot_value t j = slot_value s j).
Proof.
  intros En A Ck. destruct (slot_programmed _ _ _ _ _ _ _ clock index A Ck) as (t & F & B & V & _).
  exists t. split; [exact F |]. pose proof (asked_slot _ _ _ _ _ _ _ A) as I. change sys_pmp_count with 16 in I.
  unfold slot_byte, slot_value. rewrite B, V. unfold bytes_on, values_new. split.
  - rewrite !entry_after, Z.eqb_refl by lia.
    destruct (written_decoded role part e v (Z_to_bv 8 0) v eq_refl En) as (c & S & De).
    rewrite (proj1 (byte_settled _ (proj2 (asked_byte _ _ _ _ _ _ _ A)))) in S. apply ret_same in S as <-.
    rewrite (proj2 (asked_value _ _ _ _ _ _ _ A)) in De. exact De.
  - intros j J N. rewrite !entry_after by lia. replace (j =? i) with false by lia. auto.
Qed.

Print Assumptions does_byte_mask.
Print Assumptions does_shift_mask.
Print Assumptions does_shift_byte.
Print Assumptions does_keep_byte.
Print Assumptions does_compare.
Print Assumptions aligned_bits.
Print Assumptions does_return.
Print Assumptions follows_app.
Print Assumptions follows_last.
Print Assumptions midway_start.
Print Assumptions midway_kept.
Print Assumptions midway_same.
Print Assumptions in_place.
Print Assumptions follow_word.
Print Assumptions lane_word_same.
Print Assumptions follow_compare.
Print Assumptions check_exact.
Print Assumptions lanes_are.
Print Assumptions lanes_filter.
Print Assumptions lanes_touch.
Print Assumptions lanes_stored.
Print Assumptions follow_lanes.
Print Assumptions byte_settled.
Print Assumptions entry_twice.
Print Assumptions unlocked_word.
Print Assumptions sets_slot.
Print Assumptions slot_programmed.
Print Assumptions slot_setting.
