From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* A load address passes the tests below unchanged when it lies in RAM. *)
Lemma whole_word (x : bv 64) : subrange_vec_dec (n := 64) x 63 0 = x.
Proof.
  change (bv_extract 0 64 x = x). apply bv_eq. rewrite bv_extract_unsigned.
  change (Z.of_N 0) with 0. rewrite Z.shiftr_0_r. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.
Lemma unmasked (x : bv 64) : pm_transform_PA (Virtaddr x) 0 = Virtaddr x.
Proof.
  transitivity (Virtaddr (zero_extend' 64 (subrange_vec_dec (n := 64) x 63 0))); [reflexivity |].
  rewrite whole_word. f_equal. apply bv_eq, bv_zero_extend_unsigned. discriminate.
Qed.
Lemma same_page a : InRam a -> split_on_page_boundary (n := 64) (Z_to_bv 64 a) 4 = Ret (4, 0).
Proof.
  intros [R D]. unfold split_on_page_boundary.
  match goal with |- (if eq_vec ?x ?y then _ else _) = _ => assert (x = y) as -> end.
  { set (mask := Z_to_bv 64 (Z.ones 52 * 2^12)).
    transitivity (and_vec (n := 64) (Z_to_bv 64 a) mask); [reflexivity |].
    transitivity (and_vec (n := 64) (Z_to_bv 64 (a + 3)) mask).
    - apply bv_eq. change (bv_unsigned (bv_and (Z_to_bv 64 a) mask) = bv_unsigned (bv_and (Z_to_bv 64 (a + 3)) mask)).
      rewrite !bv_and_unsigned, !word_value by (unfold Word; lia).
      change (bv_unsigned mask) with (Z.ones 52 * 2^12). apply Z.bits_inj'. intros i I. rewrite !Z.land_spec.
      destruct (Z.ltb_spec i 12); [rewrite Z.mul_pow2_bits_low by lia; rewrite !Bool.andb_false_r; reflexivity |].
      f_equal. replace i with (i - 12 + 12) by lia. rewrite <- !Z.div_pow2_bits by lia. f_equal.
      change (2^12) with 4096. Z.to_euclidean_division_equations; lia.
    - f_equal. replace (a + 3) with (a + 4 - 1) by lia. rewrite <- sub_word, <- add_word. reflexivity. }
  match goal with |- (if ?c then _ else _) = _ => replace c with true; [reflexivity |] end.
  symmetry. unfold eq_vec. apply bool_decide_eq_true. reflexivity.
Qed.

(* The generated load of the word at u+8, up to its protection check. *)
Definition load_word := LOAD (Z_to_bv 12 8, Regidx (Z_to_bv 5 5), Regidx (Z_to_bv 5 10), false, 4).
Local Ltac to_load t := eval lazy head beta iota zeta delta -[matching_pma_region is_aligned_paddr is_aligned_vaddr
  pmpCheck add_vec_int update_subrange_vec_dec pm_transform_PA split_on_page_boundary is_valid_physaddr
  subrange_vec_dec add_vec sub_vec] in t.
Local Ltac read_known := repeat (eapply serves_read; [eassumption |]).
(* Both outcomes run the same instructions as far as the protection check. *)
Local Ltac load_checked u a F R G :=
  read_known; head_as to_load;
  lazymatch goal with |- context [pm_transform_PA ?x ?y] => replace (pm_transform_PA x y) with (Virtaddr a) by
    (symmetry; transitivity (pm_transform_PA (Virtaddr (add_vec (n := 64) (Z_to_bv 64 u) (Z_to_bv 64 8))) 0);
      [reflexivity | rewrite add_word; apply unmasked]) end;
  head_as to_load; read_known; head_as to_load;
  lazymatch goal with |- context [is_aligned_vaddr ?x 4] =>
    replace (is_aligned_vaddr x 4) with true by (symmetry; exact (virtual_aligned _ F)) end; head_as to_load;
  lazymatch goal with |- context [split_on_page_boundary ?x 4] =>
    replace (split_on_page_boundary x 4) with (Ret (4, 0) : M (Z * Z)) by (symmetry; exact (same_page _ R)) end;
  head_as to_load; read_known;
  lazymatch goal with |- context [matching_pma_region _ ?p 4] => replace p with (Physaddr a) by
    (symmetry; transitivity (Physaddr (zero_extend' (n := 64) 64
        (match pm_transform_PA (Virtaddr (add_vec (n := 64) a (Z_to_bv 64 0))) 0 with Virtaddr v => v end)));
      [reflexivity | unfold a; rewrite add_word, Z.add_0_r, unmasked, extend_word; reflexivity]) end;
  rewrite (main_memory _ F); head_as to_load; rewrite (physical_aligned _ F); head_as to_load;
  change (add_vec_int (bits_of_physaddr (Physaddr a)) (0 * 4)) with (add_vec_int (a := 64) a 0);
  rewrite (first_part _ F); within G; read_known.

Definition Loading s u (mpie : bool) := Hart s /\ register_lookup x5 s = Z_to_bv 64 u /\ InRam (u + 8) /\
  register_lookup cur_privilege s = User /\ register_lookup mstatus s = status mpie false false false.
Notation trapped := (status false false false false).
Definition known := 0x600dda7a.
Lemma load_allowed mem s u mpie k : Loading s u mpie -> read_le32 mem (u + 8) = known ->
  Serves mem s (pmpCheck (Physaddr (Z_to_bv 64 (u + 8))) 4 (Load Data) User) None [] [] k ->
  Serves mem s (execute load_word) (Retire_Success tt) [put_reg x10 (Z_to_bv 64 known)]
    [load_event (u + 8) (Z_to_bv 32 known)] (16 + k).
Proof.
  intros (H & X & R & V & S) L G. pose proof (fetchable _ R) as F. destruct H. set (a := Z_to_bv 64 (u + 8)) in *.
  destruct mpie; (eapply serves_as;
    [ load_checked u a F R G; head_as to_range;
      lazymatch goal with |- context [if ?c then false else ?e] =>
        replace (if c then false else e) with false by (symmetry; exact (not_device _ F)) end;
      read_known; head_as to_head; eapply serves_load; [exact R | exact L |]; read_known;
      eapply (serves_write _ _ (R_bitvector_64 x10) (Z_to_bv 64 known)); [apply bv_eq; vm_compute; reflexivity |];
      apply performs_serves, performs_done; reflexivity
    | reflexivity | reflexivity | reflexivity | lia]).
Qed.
Definition load_fault a := {| ExceptionContext_trap := E_Load_Access_Fault tt;
  ExceptionContext_excinfo_is_gva := false; ExceptionContext_excinfo := Z_to_bv 64 a;
  ExceptionContext_excinfo2 := None; ExceptionContext_excinst := None;
  ExceptionContext_excinst_offset := Z_to_bv 5 0; ExceptionContext_ext := None |}.
Lemma load_denied mem s u mpie pc k : Loading s u mpie -> register_lookup PC s = pc ->
  Serves mem s (pmpCheck (Physaddr (Z_to_bv 64 (u + 8))) 4 (Load Data) User) (Some (E_Load_Access_Fault tt)) [] [] k ->
  Serves mem s (execute load_word) (Trap (User, load_fault (u + 8), pc)) [] [] (14 + k).
Proof.
  intros (H & X & R & V & S) L G. pose proof (fetchable _ R) as F. destruct H. set (a := Z_to_bv 64 (u + 8)) in *.
  destruct mpie; (eapply serves_as;
    [ load_checked u a F R G; head_as to_load; read_known;
      lazymatch goal with |- context [is_valid_physaddr ?x ?y] => replace (if is_valid_physaddr x y then _ else _) with
        (returnM (subrange_vec_dec (n := 64) a 63 0) : M (mword 64)) 
          by (destruct (is_valid_physaddr x y); reflexivity) end;
      rewrite whole_word; head_as to_load; read_known; apply performs_serves, performs_done;
      transitivity (Trap (User, {| ExceptionContext_trap := E_Load_Access_Fault tt;
        ExceptionContext_excinfo_is_gva := false; ExceptionContext_excinfo := a;
        ExceptionContext_excinfo2 := None; ExceptionContext_excinst := None;
        ExceptionContext_excinst_offset := bv_extract 0 5 (sub_vec (n := 64) a a);
        ExceptionContext_ext := None |}, pc));
        [reflexivity | unfold a, load_fault; rewrite sub_word, Z.sub_diag; do 4 f_equal; apply bv_eq; reflexivity]
    | reflexivity | reflexivity | reflexivity | lia]).
Qed.

(* Trap entry for the denied load, from User with interrupts off. *)
Definition fault_saves a (old pc : bv 64) : list update :=
  [put_reg mcause (Z_to_bv 64 (bv_unsigned old mod 2^63)); put_reg mcause (Z_to_bv 64 5);
   put_reg mstatus trapped; put_reg mstatus trapped; put_reg mstatus trapped; put_reg mstatus trapped;
   put_reg mstatus trapped;
   put_reg mtval (Z_to_bv 64 a); put_reg mtval2 (Z_to_bv 64 0); put_reg mtinst (Z_to_bv 64 0);
   put_reg mepc pc; put_reg cur_privilege Machine].
Local Ltac seen_here := repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity];
  first [eassumption | reflexivity].
Local Ltac fault_get := eapply performs_read; [seen_here |].
Local Ltac fault_set tac := eapply performs_write; [tac |].
Local Ltac fault_put := fault_set ltac:(first [reflexivity | apply bv_eq; reflexivity]).
Local Ltac to_fault t := eval lazy head beta iota zeta delta -[exception_handler] in t.
Lemma fault_delivered mem s a pc t mpie w :
  Hart s -> register_lookup cur_privilege s = User -> register_lookup mstatus s = status mpie false false false ->
  register_lookup mtvec s = Z_to_bv 64 t -> t mod 4 = 0 ->
  Serves mem s (after_active (Step_Execute (Trap (User, load_fault a, pc), w))) false
    (fault_saves a (register_lookup mcause s) pc ++
      [put_reg nextPC (Z_to_bv 64 t); put_reg PC (Z_to_bv 64 t); put_reg written_event_index None]) [] 38.
Proof.
  intros [? ? ? ? ? ? ? ? ? ? ? ? ? ?] P S V D.
  assert (Performs mem s (exception_handler User (load_fault a) pc) (Z_to_bv 64 t)
    (fault_saves a (register_lookup mcause s) pc) [] 31) as H%performs_serves.
  { do 4 fault_get; try fault_get; fault_set ltac:(apply interrupt_cleared); fault_get;
      fault_set ltac:(etransitivity; [apply code_written | apply bv_eq; reflexivity]); do 2 fault_get;
      fault_set ltac:(destruct mpie; apply bv_eq; reflexivity); fault_get; fault_put;
      do 2 (do 2 fault_get; fault_put); fault_get; fault_put;
      do 5 fault_put; do 6 fault_get.
    rewrite direct_vector; [apply performs_done; reflexivity |].
    rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with 18446744073709551616.
    Z.to_euclidean_division_equations; lia. }
  eapply serves_as; [head_as to_fault; within H | reflexivity ..].
  unfold fault_saves. cbn [updated List.fold_left]. eapply (serves_write _ _ (R_bitvector_64 nextPC)); [reflexivity |].
  do 2 (eapply serves_read; [through_writes |]).
  eapply (serves_write _ _ (R_bitvector_64 PC)); [reflexivity |]. eapply serves_read; [through_writes |].
  eapply serves_write; [reflexivity |]. eapply serves_read; [through_writes |].
  apply performs_serves, performs_done. reflexivity.
Qed.

Lemma load_word_encodes : Encodes 0x0082a503 load_word.
Proof. constructor; vm_compute; repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal]. Qed.

Print Assumptions whole_word.
Print Assumptions unmasked.
Print Assumptions same_page.
Print Assumptions load_allowed.
Print Assumptions load_denied.
Print Assumptions fault_delivered.
Print Assumptions load_word_encodes.
