(* K0.12. The generated execution of a load with any operands. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads Access Fault.
From K12 Require Import Supply Split Guard Assembled Parts Registers.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* A User hart whose slot 0 opens the window above b for reading. *)
Record Confined s b (mpie : bool) : Prop := {
  confined_hart : Hart s;
  confined_mode : register_lookup cur_privilege s = User;
  confined_status : register_lookup mstatus s = status mpie false false false;
  confined_slots : Guarded 0x1d (slot0 b) s
}.
Local Ltac opened_facts C := destruct C as [[? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ?].

Definition whole_address := {| AccessInfo_eff_privilege := User; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}.
Ltac read_facts := repeat (eapply does_read; [eassumption |]).
Lemma access_rules mem s b mpie : Confined s b mpie -> Does mem s (default_access_info (Load Data)) whole_address []
  [] 4.
Proof. intro C. opened_facts C. destruct mpie; read_facts; apply does_done; reflexivity. Qed.

(* The address of a load, and what its instruction does with the bytes. *)
Definition signed_offset i := if i <? 2048 then i else i - 4096.
Definition target s rs1 i := (bv_unsigned (held s rs1) + signed_offset i) mod 2^64.
Definition extended (u : bool) n v := if u || (v <? 2^(8 * n - 1)) then v else v - 2^(8 * n).
Lemma offset_word i : 0 <= i < 4096 -> sign_extend' (n := 12) 64 (Z_to_bv 12 i) = Z_to_bv 64 (signed_offset i).
Proof.
  intro I. apply bv_eq. transitivity (bv_unsigned (bv_sign_extend 64 (Z_to_bv 12 i))); [reflexivity |].
  rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned. f_equal. unfold bv_signed, bv_swrap.
  rewrite Z_to_bv_small by exact I.
  change (bv_half_modulus 12) with 2048. unfold bv_wrap, signed_offset. change (bv_modulus 12) with 4096.
  destruct (Z.ltb_spec i 2048); Z.to_euclidean_division_equations; lia.
Qed.
Lemma target_word s rs1 i : 0 <= i < 4096 ->
  add_vec (n := 64) (held s rs1) (sign_extend' (n := 12) 64 (Z_to_bv 12 i)) = Z_to_bv 64 (target s rs1 i).
Proof.
  intro I. rewrite offset_word by exact I. rewrite <- (Z_to_bv_bv_unsigned _ (held s rs1)) at 1. rewrite add_word.
  apply bv_eq. unfold target. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z.mod_mod by discriminate. reflexivity.
Qed.
Lemma target_range s rs1 i : Word (target s rs1 i).
Proof. apply Z.mod_pos_bound. reflexivity. Qed.
Lemma sign_word (m : N) v : (0 < m)%N -> 0 <= v < 2^Z.of_N m ->
  bv_sign_extend 64 (Z_to_bv m v) = Z_to_bv 64 (if v <? 2^(Z.of_N m - 1) then v else v - 2^Z.of_N m).
Proof.
  intros M V. apply bv_eq. rewrite bv_sign_extend_unsigned, Z_to_bv_unsigned. f_equal. unfold bv_signed, bv_swrap.
  rewrite Z_to_bv_small by exact V. unfold bv_wrap, bv_half_modulus, bv_modulus.
  assert (2^Z.of_N m = 2 * 2^(Z.of_N m - 1)) as E by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  rewrite E in V |- *. revert V. generalize (2^(Z.of_N m - 1)). clear. intros h V.
  replace (2 * h / 2) with h by (rewrite Z.mul_comm, Z.div_mul; lia). destruct (Z.ltb_spec v h).
  - rewrite Z.mod_small by lia. lia.
  - replace (v + h) with (v - h + 1 * (2 * h)) by lia. rewrite Z.mod_add, Z.mod_small by lia. lia.
Qed.
Definition load_value u mem a n := Z_to_bv 64 (extended u n (read_le mem a (Z.to_nat n))).
Lemma extended_word mem a n u : In n sizes -> extend_value u (read_value mem a n) = load_value u mem a n.
Proof.
  intro I. unfold load_value. pose proof (read_le_range mem a (Z.to_nat n)) as R. unfold read_value.
  cbn [sizes In] in I.
  destruct I as [<- | [<- | [<- | [<- | []]]]]; lazymatch type of R with context [read_le _ _ ?k] =>
    generalize dependent (read_le mem a k) end; intros v R; (destruct u; [apply bv_eq; rewrite Z_to_bv_unsigned |]).
  all: lazymatch goal with
    | |- bv_unsigned (extend_value _ (Z_to_bv ?m ?v)) = _ => let m := eval vm_compute in m in
      transitivity (bv_unsigned (bv_zero_extend 64 (Z_to_bv m v))); [reflexivity |];
      rewrite bv_zero_extend_unsigned by (vm_compute; discriminate); rewrite Z_to_bv_small by exact R; symmetry;
        apply Z.mod_small;
      split; [apply R | eapply Z.lt_le_trans; [apply R | vm_compute; discriminate]]
    | |- extend_value _ (Z_to_bv ?m ?v) = _ => let m := eval vm_compute in m in
      transitivity (bv_sign_extend 64 (Z_to_bv m v)); [reflexivity | exact (sign_word m v ltac:(reflexivity) R)] end.
Qed.

Ltac walks f := head_does f; repeat (lazymatch goal with
  |- Does _ _ (Next (RegRead ?r _) _) _ _ _ _ => eapply (does_read _ _ r); [eassumption |] end; head_does f).
Lemma fault_address mem s b mpie v p c : Confined s b mpie ->
  Does mem s (exception_vaddr whole_address v (Physaddr p) (Physaddr (Z_to_bv 64 c))) (Z_to_bv 64 c) [] [] 1.
Proof.
  intro C. opened_facts C. destruct v as [v].
  walks ltac:(fun t => eval lazy head beta iota zeta delta -[is_valid_physaddr subrange_vec_dec] in t).
  replace (if is_valid_physaddr k03_regions (Physaddr (Z_to_bv 64 c)) then _ else _) with
    (returnM (subrange_vec_dec (n := 64) (Z_to_bv 64 c) 63 0) : M (mword 64))
    by (destruct (is_valid_physaddr k03_regions (Physaddr (Z_to_bv 64 c))); reflexivity).
  apply does_done. apply whole_word.
Qed.
(* The generated copy of the whole result into itself. *)
Lemma copied mem a n : In n sizes ->
  update_subrange_vec_dec (zeros' (8 * n)) (8 * (0 + n) - 1) (8 * 0) (autocast (T := mword) (m :=
    8 * n) (read_value mem a n)) = read_value mem a n.
Proof.
  intro I. pose proof (joined mem a 1 n 0) as J. rewrite Z.add_0_r in J. cbn [sizes In] in I.
  destruct I as [<- | [<- | [<- | [<- | []]]]]; (etransitivity; [|apply J; [in_list | lia]]); f_equal; apply bv_eq;
    reflexivity.
Qed.
Local Opaque checked_mem_read exception_vaddr.
Local Ltac to_data t := eval lazy head beta iota zeta delta -[checked_mem_read exception_vaddr default_access_info
  rX_bits wX_bits is_aligned_vaddr split_on_page_boundary pm_transform_PA extend_value add_vec sub_vec
  sign_extend' is_valid_physaddr subrange_vec_dec autocast read_value Z_to_bv Z.eqb Z.gtb] in t.
Local Ltac walk := walks to_data.
Definition access_fault a o := {| ExceptionContext_trap := E_Load_Access_Fault tt;
  ExceptionContext_excinfo_is_gva := false; ExceptionContext_excinfo := Z_to_bv 64 a;
  ExceptionContext_excinfo2 := None; ExceptionContext_excinst := None;
  ExceptionContext_excinst_offset := o; ExceptionContext_ext := None |}.
Definition carried_out b a n (pc : bv 64) := if whole b a n then Retire_Success tt else
  Trap (User, access_fault (blamed b a) (Z_to_bv 5 (blamed b a - a)), pc).
Lemma offset_told c a pc :
  with_excinst_offset (Trap (User, mem_exception_context refusal (Z_to_bv 64 c) whole_address, pc))
    (Virtaddr (Z_to_bv 64 a)) =
  Trap (User, access_fault c (Z_to_bv 5 (c - a)), pc).
Proof.
  transitivity (Trap (User, access_fault c (bv_extract 0 5 (sub_vec (n := 64) (Z_to_bv 64 c) (Z_to_bv 64 a))), pc));
    [reflexivity |].
  do 4 f_equal. rewrite sub_word. apply bv_eq. rewrite bv_extract_unsigned, !Z_to_bv_unsigned. change (Z.of_N 0) with 0.
  rewrite Z.shiftr_0_r. unfold bv_wrap. change (bv_modulus 5) with 32.
  change (bv_modulus 64) with (32 * 576460752303423488).
  Z.to_euclidean_division_equations; lia.
Qed.
Lemma load_runs mem s b mpie pc rs1 rd i u n : Allowed b -> Confined s b mpie -> In n sizes ->
  0 <= rs1 < 32 -> 0 <= rd < 32 -> 0 <= i < 4096 -> register_lookup PC s = pc -> let a := target s rs1 i in
  Does mem s (execute (LOAD (Z_to_bv 12 i, numbered rs1, numbered rd, u, n))) (carried_out b a n pc)
    (if whole b a n then put_gpr rd (load_value u mem a n) else []) (readings mem a (part n a)
      (Z.to_nat (pieces b a n)))
    (10 + cost rs1 + 6 * Z.to_nat (pieces b a n) + if whole b a n then 1 + cost rd else 81).
Proof.
  intros A C I J K L P a. pose proof (access_rules mem s b mpie C) as Ru.
  pose proof (gpr_read mem s rs1 J) as Rd. pose proof (gpr_write mem s rd (load_value u mem a n) K) as Wr.
  pose proof (target_word s rs1 i L) as T. pose proof (target_range s rs1 i) as V. fold a in T, V.
  pose proof (reads_memory mem s b a n A V I (confined_slots _ _ _ C) (confined_hart _ _ _ C)) as Mr.
  destruct (page_split a n V I) as (y & z & Y). assert ((n >? 0) = true) as Pos by (cbn [sizes In] in I; lia).
  clearbody a. pose proof C as C'. opened_facts C.
  lazymatch goal with |- Does _ _ (execute (LOAD (?i, ?r, ?d, ?u, ?n))) _ _ _ _ =>
    change (execute (LOAD (i, r, d, u, n))) with (execute_LOAD i r d u n) end. unfold execute_LOAD.
  lazymatch goal with |- context [@Defs.assert_exp' ?E ?c ?m] =>
    assert (exists p, @Defs.assert_exp' E c m = Defs.returnm p) as [p W] by
      (cbn [sizes In] in I; destruct I as [<- | [<- | [<- | [<- | []]]]]; eexists; reflexivity) end. rewrite W.
  unfold carried_out. unfold memory_answer in Mr. destruct (whole b a n).
  all: eapply does_as; [head_does to_data; runs_part Ru; head_does to_data; runs_part Rd; walk;
    lazymatch goal with |- context [pm_transform_PA ?x ?y] => replace (pm_transform_PA x y)
      with (Virtaddr (Z_to_bv 64 a)) by
      (rewrite <- T; symmetry; apply unmasked) end;
    lazymatch goal with |- context [if generic_eq Bare Bare then ?x else ?y] =>
      change (if generic_eq Bare Bare then x else y) with x end; walk;
    destruct (is_aligned_vaddr (Virtaddr (Z_to_bv 64 a)) n); head_does to_data;
    change (bits_of_virtaddr (Virtaddr (Z_to_bv 64 a))) with (Z_to_bv 64 a); rewrite Y; walk;
    lazymatch goal with |- context [?x >? 0] => change x with n end; rewrite Pos; walk;
    lazymatch goal with |- context [checked_mem_read _ _ _ ?p _ _ _ _ _] => replace p with (Physaddr (Z_to_bv 64 a)) by
      (symmetry; transitivity (Physaddr (zero_extend' (n := 64)
        64 (match pm_transform_PA (Virtaddr (add_vec_int (a := 64) (Z_to_bv 64 a) 0)) 0
        with Virtaddr v => v end))); [reflexivity | rewrite add_offset, Z.add_0_r, unmasked, extend_word;
          reflexivity]) end;
    runs_part Mr; walk;
    lazymatch goal with
    | |- context [exception_vaddr ?w ?v (Physaddr ?p) (Physaddr (Z_to_bv 64 ?c))] =>
      change w with whole_address; pose proof (fault_address mem s b mpie v p c C') as Fa; runs_part Fa; walk;
        apply does_done; apply offset_told
    | |- context [?x >? 0] => change x with (n - n); rewrite Z.sub_diag; change (0 >? 0) with false; walk;
      lazymatch goal with |- context [@update_subrange_vec_dec ?m ?z ?h ?l ?v] =>
        replace (@update_subrange_vec_dec m z h l v) with (read_value mem a n) by (symmetry;
          exact (copied mem a n I)) end;
      rewrite (extended_word mem a n u I); runs_part Wr; walk; apply does_done; reflexivity end |..].
  all: rewrite ?List.app_nil_l, ?List.app_nil_r; try reflexivity. all: lia.
Qed.
Local Transparent checked_mem_read exception_vaddr.

Print Assumptions access_rules.
Print Assumptions offset_word.
Print Assumptions target_word.
Print Assumptions target_range.
Print Assumptions sign_word.
Print Assumptions extended_word.
Print Assumptions fault_address.
Print Assumptions copied.
Print Assumptions offset_told.
Print Assumptions load_runs.
