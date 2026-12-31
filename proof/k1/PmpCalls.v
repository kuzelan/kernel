(* K1.10. Calls that read, write or compare PMP registers. *)
From Stdlib Require Import NArith ZArith List Lia.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Program.
From K10 Require Import Handler.
From K12 Require Import Registers Execute.
From K1 Require Import Representable Rights Slots Masked Unlocked Packed Code Routine.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* K0.12's gpr_read has this for its relation Does. Follows is about Serves. *)
Lemma pmp_source mem s r : 0 <= r < 32 ->
  exists n, Serves mem s (rX_bits (xreg r)) (held s r) [] [] n.
Proof.
  intros R. apply result_serves. unfold xreg, rX_bits. rewrite small_number by exact R.
  apply numbers in R. cbn [map seq In] in R. repeat destruct R as [<- | R]; [.. | contradiction].
  all: try reflexivity. replace (held s (Z.of_nat 0)) with (zeros' 64) by (apply bv_eq; reflexivity). reflexivity.
Qed.

(* CSRRW with a zero destination does not read the old value. *)
Lemma pmp_write_csr mem s csr r v ws : 0 <= r < 32 -> held s r = v ->
  (exists n, Serves mem s (doCSR csr v (xreg 0) CSRRW CSRWrite) (Retire_Success tt) ws [] n) ->
  exists n, Serves mem s (execute (CSRReg (csr, xreg r, xreg 0, CSRRW))) (Retire_Success tt) ws [] n.
Proof.
  intros R <- [n W]. destruct (pmp_source mem s r R) as [m X]. exists (m + n)%nat.
  exact (serves_bind mem s _ (fun x => doCSR csr x (xreg 0) CSRRW CSRWrite) _ _ _ _ _ _ _ _ X W).
Qed.
Lemma pmp_put_address mem s i r v : 0 <= i < 16 -> 0 <= r < 32 -> register_lookup cur_privilege s = Machine ->
  held s r = v -> pmpLocked (slot_byte s i) = false -> pmpTORLocked (slot_byte s (i + 1)) = false -> value_kept v ->
  exists n, Serves mem s (execute (CSRReg (address_csr i, xreg r, xreg 0, CSRRW))) (Retire_Success tt)
    [put_reg pmpaddr_n (vec_update_dec (register_lookup pmpaddr_n s) i v)] [] n.
Proof.
  intros I R P V L T K. apply (pmp_write_csr _ _ _ _ v _ R V).
  destruct (address_written mem s i v I L T K) as [n W].
  set (new := vec_update_dec (register_lookup pmpaddr_n s) i v) in *.
  destruct (result_serves mem (updated [put_reg pmpaddr_n new] s) _ _ (address_read _ i)) as [m X].
  each_slot i I; exists (2 + (n + m))%nat; do 2 reads_any; exact (then_reads_serves _ _ _ _ _ _ _ _ W X).
Qed.

(* The immediate is a signed 13-bit displacement. *)
Lemma pmp_compare mem s a o r q : 0 <= r < 32 -> 0 <= q < 32 -> -4096 <= o < 4096 ->
  InRam (a + o) -> register_lookup PC s = Z_to_bv 64 a ->
  exists n, Serves mem s (execute (BTYPE (Z_to_bv 13 o, xreg q, xreg r, BNE))) (Retire_Success tt)
    (if eq_vec (n := 64) (held s r) (held s q) then [] else [put_reg nextPC (Z_to_bv 64 (a + o))]) [] n.
Proof.
  intros R Q O A P.
  assert (sign_extend' (n := 13) 64 (Z_to_bv 13 o) = Z_to_bv 64 o) as E.
  { change (bv_sign_extend 64 (Z_to_bv 13 o) = Z_to_bv 64 o).
    replace (Z_to_bv 13 o) with (Z_to_bv 13 (o mod 8192)).
    2: { apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 13) with 8192.
      apply Z.mod_mod. discriminate. }
    rewrite sign_word by (first [reflexivity | apply Z.mod_pos_bound; reflexivity]).
    change (2 ^ (Z.of_N 13 - 1)) with 4096. change (2 ^ Z.of_N 13) with 8192. f_equal.
    destruct (Z.ltb_spec (o mod 8192) 4096); Z.to_euclidean_division_equations; lia. }
  destruct (pmp_source mem s r R) as [n X]. destruct (pmp_source mem s q Q) as [m Y].
  destruct (eq_vec (n := 64) (held s r) (held s q)) eqn:D; eexists; (eapply serves_as;
    [cbn [execute]; unfold execute_BTYPE; cbv iota; within X; cbn [Defs.bind iMon_bind]; within Y;
     cbn [Defs.bind iMon_bind];
     change (neq_vec (n := 64) (held s r) (held s q)) with (negb (eq_vec (n := 64) (held s r) (held s q)));
     rewrite D | reflexivity ..]).
  - all_done.
  - reads_any. apply performs_serves. apply (jump_performs mem s (a + o)); [exact A |]. rewrite E. apply add_word.
Qed.

(* after n is the complete vector after the first n lanes of group g. *)
Definition pmp_lanes (after : nat -> vec (mword 8) 64) :=
  map (fun n => put_reg pmpcfg_n (after n)) (seq 1 8).
Definition pmp_fill g (f : Z -> mword 8) (after : nat -> vec (mword 8) 64) :=
  forall j, (j < 8)%nat ->
    let i := 8 * g + Z.of_nat j in
    pmpLocked (vec_access_dec (after j) i) = false /\ legal_config (f (Z.of_nat j)) = true /\
    vec_update_dec (after j) i (f (Z.of_nat j)) = after (S j).
Lemma pmp_write_bytes mem s g w f after : 0 <= g < 2 -> Packs w f ->
  register_lookup pmpcfg_n s = after 0%nat -> pmp_fill g f after ->
  exists n, Serves mem s (pmpWriteCfgReg (2 * g) w) tt (pmp_lanes after) [] n.
Proof.
  intros G P Start Fill. unfold pmpWriteCfgReg.
  replace (Z.rem (2 * g) 2 =? 0) with true by (assert (g = 0 \/ g = 1) as [-> | ->] by lia; reflexivity).
  change (assert_exp' true _) with (Ret (eq_refl true) : M (true = true)). cbn [Defs.bind iMon_bind].
  unfold Defs.foreach_ZM_up. change (S (Z.abs_nat (0 - 7))) with 8%nat.
  set (body := fun (i : Z) (_ : unit) => _).
  assert (forall j st, (j < 8)%nat -> register_lookup pmpcfg_n st = after j ->
    Serves mem st (body (Z.of_nat j) tt) tt [put_reg pmpcfg_n (after (S j))] [] 3) as Lane.
  { intros j st J E. destruct (Fill j J) as (U & L & W). unfold body.
    replace (2 * g * 4 + Z.of_nat j <? sys_pmp_usable_count) with true
      by (symmetry; apply Z.ltb_lt; change sys_pmp_usable_count with 16; lia).
    do 2 (eapply serves_read; [exact E |]).
    replace (autocast (subrange_vec_dec w (8 * Z.of_nat j + 7) (8 * Z.of_nat j))) with (f (Z.of_nat j)).
    2: { rewrite <- (lane_of w f (Z.of_nat j) P ltac:(lia)).
      do 8 (destruct j as [|j]; [reflexivity |]). lia. }
    replace (2 * g * 4 + Z.of_nat j) with (8 * g + Z.of_nat j) by lia.
    rewrite (legal_stored _ _ U L). eapply serves_write; [exact W | all_done]. }
  assert (forall n j st, (j + n = 8)%nat -> register_lookup pmpcfg_n st = after j ->
    exists m, Serves mem st (Defs.foreach_ZM_up' (Z.of_nat j) 7 1 n tt body) tt
      (map (fun k => put_reg pmpcfg_n (after k)) (seq (S j) n)) [] m) as Loop.
  { induction n as [| n IH]; intros j st J E; cbn [Defs.foreach_ZM_up'].
    - replace (Z.of_nat j <=? 7) with false by lia. exists 0%nat. all_done.
    - replace (Z.of_nat j <=? 7) with true by lia.
      destruct (IH (S j) (updated [put_reg pmpcfg_n (after (S j))] st) ltac:(lia)
        (register_lookup_set _ _ _)) as [m X].
      replace (Z.of_nat (S j)) with (Z.of_nat j + 1) in X by lia.
      exists (3 + m)%nat. exact (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ (Lane j st ltac:(lia) E) X). }
  exact (Loop 8%nat 0%nat s eq_refl Start).
Qed.
Lemma pmp_put_bytes mem s g r w f after : 0 <= g < 2 -> 0 <= r < 32 ->
  register_lookup cur_privilege s = Machine -> held s r = w -> Packs w f ->
  register_lookup pmpcfg_n s = after 0%nat -> pmp_fill g f after ->
  exists n, Serves mem s (execute (CSRReg (bytes_csr (8 * g), xreg r, xreg 0, CSRRW)))
    (Retire_Success tt) (pmp_lanes after) [] n.
Proof.
  intros G R M V P E Fill. apply (pmp_write_csr _ _ _ _ w _ R V).
  destruct (pmp_write_bytes mem s g w f after G P E Fill) as [n W].
  destruct (bytes_read mem (updated (pmp_lanes after) s) g G) as [_ [m X]].
  assert (g = 0 \/ g = 1) as [-> | ->] by lia; exists (2 + (n + m))%nat; do 2 reads_any;
    exact (then_reads_serves _ _ _ _ _ _ _ _ W X).
Qed.

(* Word k of any sequence that fits in RAM. *)
Lemma pmp_in_place b n (word : nat -> Z) inst k :
  b mod 4 = 0 /\ 0x80000000 <= b /\ b + 4 * Z.of_nat n <= 0x87e00000 ->
  (forall j, (j < n)%nat -> Encodes (word j) (inst j)) -> (k < n)%nat ->
  InRam (b + 4 * Z.of_nat k) /\ Encodes (word k) (inst k).
Proof.
  intros (D & L & H) E K. split; [| exact (E k K)]. split; [lia |]. Z.to_euclidean_division_equations; lia.
Qed.

(* Keep the frame at every prefix. Its PC is the address of the next fetch. *)
Definition pmp_run mem clock index s calls final t changed :=
  Follows mem clock index s calls final t /\ frame s t changed /\
  forall n a w ws, nth_error calls n = Some (a, w, ws) ->
    exists u, Follows mem clock index s (firstn n calls) a u /\ frame s u changed.
Lemma pmp_join mem clock index s xs a t ys b u changed :
  pmp_run mem clock index s xs a t changed ->
  pmp_run mem clock (index + Z.of_nat (length xs)) t ys b u changed ->
  pmp_run mem clock index s (xs ++ ys) b u changed.
Proof.
  intros (F & G & P) (H & K & Q). split; [exact (follows_app _ _ _ _ _ _ _ _ _ _ F H) |].
  split; [intros r J; rewrite K by exact J; exact (G r J) |].
  intros n pc w ws E. rewrite firstn_app. destruct (Nat.lt_ge_cases n (length xs)) as [N | N].
  - rewrite nth_error_app1 in E by exact N. replace (n - length xs)%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r. exact (P n _ _ _ E).
  - rewrite nth_error_app2 in E by exact N. rewrite firstn_all2 by exact N.
    destruct (Q _ _ _ _ E) as (v & V & W). exists v. split; [exact (follows_app _ _ _ _ _ _ _ _ _ _ F V) |].
    intros r J. rewrite W by exact J. exact (G r J).
Qed.
Lemma pmp_one mem clock index s a w ws b t changed :
  Follows mem clock index s [(a, w, ws)] b t -> frame s t changed ->
  pmp_run mem clock index s [(a, w, ws)] b t changed.
Proof.
  intros F G. split; [exact F |]. split; [exact G |].
  intros [|[|n]] pc v us E; try discriminate. injection E as -> -> ->. exists s.
  split; [split; [apply F | reflexivity] | intros r _; reflexivity].
Qed.

(* The result of one instruction, apart from the changes that every call may make. *)
Lemma pmp_follow_word mem clock index s a w inst own target :
  InRam a -> Encodes w inst -> Masked s a -> read_le32 mem a = w -> may_fetch s a ->
  (forall j, clocked (clock j)) -> (forall r, In r (map (@projT1 _ _) own) -> In r touched) ->
  (forall u, frame s u bookkept -> register_lookup PC u = Z_to_bv 64 a ->
    exists n, Serves mem u (execute inst) (Retire_Success tt) own [] n) ->
  register_lookup nextPC (updated (put_reg nextPC (Z_to_bv 64 (a + 4)) :: own) s) = Z_to_bv 64 target ->
  exists t, Follows mem clock index s [(a, w, filter of_pmp own)] target t /\ frame (updated own s) t bookkept.
Proof.
  intros R E M W G C O X N.
  destruct (masked_call mem s a w inst index own target (clock index) M R E W G (C index) O
    (fun u F P _ => X u F P) N) as (ws & n & A & B & H & T & D).
  exists (updated ws (updated (clock index) s)). split; [| exact H]. split; [exact M |]. exists ws, n.
  exact (conj A (conj B (conj D (conj T eq_refl)))).
Qed.

Lemma pmp_held s t r changed : 0 <= r < 32 -> frame s t (bookkept ++ changed) ->
  ~ In (gpr r) changed -> held t r = held s r.
Proof.
  intros R F D. unfold held. destruct (r =? 0); [reflexivity |]. apply (F (gpr r)).
  intros H. apply in_app_or in H as [H | H]; [| contradiction]. clear F D.
  apply numbers in R. cbn [map seq In] in R. repeat destruct R as [<- | R]; [.. | contradiction].
  all: cbn in H; repeat destruct H as [H | H]; discriminate H || exact H.
Qed.

(* The eight writes all go to the configuration vector. The last one supplies its new value. *)
Lemma pmp_follow_lanes mem clock index s a w inst after : InRam a -> Encodes w inst ->
  Masked s a -> read_le32 mem a = w -> may_fetch s a -> (forall j, clocked (clock j)) ->
  (forall u, frame s u bookkept -> exists n, Serves mem u (execute inst) (Retire_Success tt) (pmp_lanes after) [] n) ->
  exists t, Follows mem clock index s [(a, w, pmp_lanes after)] (a + 4) t /\
    register_lookup pmpcfg_n t = after 8%nat /\ frame s t (bookkept ++ [R_vector_64_bitvector_8 pmpcfg_n]).
Proof.
  intros R E M W G C X.
  assert (forall r, In r (map (@projT1 _ _) (pmp_lanes after)) -> r = R_vector_64_bitvector_8 pmpcfg_n) as Only.
  { intros r H. unfold pmp_lanes in H. rewrite map_map in H. apply in_map_iff in H as (j & <- & _). reflexivity. }
  destruct (pmp_follow_word mem clock index s a w inst (pmp_lanes after) (a + 4) R E M W G C)
    as (t & T & F).
  - intros r H. rewrite (Only _ H). cbn. tauto.
  - intros u H _. exact (X u H).
  - change (register_lookup nextPC (updated (pmp_lanes after) (register_set nextPC (Z_to_bv 64 (a + 4)) s)) =
      Z_to_bv 64 (a + 4)).
    rewrite updated_elsewhere by (intros H; apply Only in H; discriminate). apply register_lookup_set.
  - exists t. split; [exact T |]. split.
    + rewrite F by (cbn; intuition discriminate).
      cbn [pmp_lanes seq map updated List.fold_left projT1 projT2 put_reg]. apply register_lookup_set.
    + intros r H. rewrite F by (intro J; apply H, in_or_app; auto). apply updated_elsewhere.
      intro J. apply H, in_or_app. right. left. symmetry. exact (Only _ J).
Qed.

Print Assumptions pmp_source.
Print Assumptions pmp_write_csr.
Print Assumptions pmp_put_address.
Print Assumptions pmp_compare.
Print Assumptions pmp_write_bytes.
Print Assumptions pmp_put_bytes.
Print Assumptions pmp_in_place.
Print Assumptions pmp_join.
Print Assumptions pmp_one.
Print Assumptions pmp_follow_word.
Print Assumptions pmp_held.
Print Assumptions pmp_follow_lanes.
