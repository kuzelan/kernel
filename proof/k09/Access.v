From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps.
From K09 Require Import Loads.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* Slot 0 holds configuration c and encoded address x. The other slots are off. *)
Definition configs c := vec_init_fn 64 (fun i => Z_to_bv 8 (if i =? 0 then c else 0)).
Definition addresses x := vec_init_fn 64 (fun i => Z_to_bv 64 (if i =? 0 then x else 0)).
Definition Guarded c x s : Prop :=
  register_lookup pmpcfg_n s = configs c /\ register_lookup pmpaddr_n s = addresses x.
(* Off with any address, or the User page with one of the two permissions. *)
Definition Installed b c x := c = 0 \/ (c = 0x1c \/ c = 0x1d) /\ x = b / 4 + 1535.
Definition fault_of (access : MemoryAccessType mem_payload) :=
  match access with
  | InstructionFetch _ => E_Fetch_Access_Fault tt | Load _ => E_Load_Access_Fault tt | _ => E_SAMO_Access_Fault tt
  end.
Definition permits c (access : MemoryAccessType mem_payload) :=
  Z.testbit c (match access with InstructionFetch _ => 2 | Load _ => 0 | _ => 1 end).
Definition in_window b c a := negb (c =? 0) && (b + 4096 <=? a) && (a <? b + 8192).

Lemma entry_match b c x a prev : Allowed b -> InRam a -> Installed b c x ->
  pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 4) (Z_to_bv 8 c) (Z_to_bv 64 x) prev =
  Ret (if in_window b c a then PMP_Match else PMP_NoMatch).
Proof.
  intros A R [-> | [C ->]]; [reflexivity |].
  transitivity (pmpMatchAddr (Physaddr (Z_to_bv 64 a)) (Z_to_bv 64 4) (slot_cfg 0) (slots_at b 0) prev);
    [destruct C as [-> | ->]; reflexivity |].
  rewrite window by assumption. f_equal. unfold in_window, pmpRangeMatch.
  replace (c =? 0) with false by (destruct C as [-> | ->]; reflexivity). cbn [negb andb].
  destruct A as (D & L & H), R as [R M]. assert (forall k, k mod 4 = 0 -> a < k -> a + 4 <= k) as G
    by (intros; Z.to_euclidean_division_equations; lia).
  assert ((b + 4096) mod 4 = 0 /\ (b + 8192) mod 4 = 0) as [D1 D2] by (split; Z.to_euclidean_division_equations; lia).
  pose proof (G _ D1) as G1. pose proof (G _ D2) as G2. clear D M G D1 D2.
  destruct (Z.leb_spec (b + 4096) a), (Z.ltb_spec a (b + 8192)), (Z.leb_spec (a + 4) (b + 4096)),
    (Z.leb_spec (b + 8192) a), (Z.leb_spec (a + 4) (b + 8192)); cbn [andb orb]; reflexivity || lia.
Qed.

(* Answer the match test of one slot. *)
Local Ltac slot r tac :=
  lazymatch goal with |- context [pmpMatchAddr ?a ?w ?c ?d ?e] =>
    replace (pmpMatchAddr a w c d e) with (Ret r : M pmpAddrMatch) by tac end; head_with to_test.
Local Ltac off_slot := consume pmpcfg_n; consume pmpaddr_n; do 2 consume pmpcfg_n; consume pmpaddr_n; head_with to_test;
  slot PMP_NoMatch ltac:(reflexivity).

(* What the generated check answers, for each access type at each address. *)
Lemma checks mem s b c x a access machine :
  Allowed b -> InRam a -> Installed b c x -> Guarded c x s ->
  In access [InstructionFetch tt; Load Data; Store Data] ->
  Performs mem s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 access (destination machine))
    (if machine || (in_window b c a && permits c access) then None else Some (fault_of access)) [] []
    (if in_window b c a then 3 else 78).
Proof.
  intros A R I [C X] K. pose proof (fun prev => entry_match b c x a prev A R I) as W.
  assert (in_window b c a = true -> c = 0x1c \/ c = 0x1d) as P
    by (destruct I as [-> | [I _]]; [discriminate | auto]).
  destruct (in_window b c a); do 2 consume pmpcfg_n; consume pmpaddr_n; head_with to_test;
    [slot PMP_Match ltac:(symmetry; apply W) | slot PMP_NoMatch ltac:(symmetry; apply W)]; cbn [andb].
  - specialize (P eq_refl). cbn [In] in K.
    destruct P as [-> | ->], K as [<- | [<- | [<- | []]]], machine; apply performs_done; reflexivity.
  - do 15 off_slot.
    destruct machine; cbn [orb]; [apply performs_done; reflexivity |].
    cbn [In] in K. destruct K as [<- | [<- | [<- | []]]]; apply performs_done; reflexivity.
Qed.

(* The registers no instruction here writes and no protection or timer uses. *)
Record Hart s : Prop := {
  soft_clear : register_lookup msip s = Z_to_bv 32 0;
  count_open : register_lookup mcountinhibit s = Z_to_bv 32 0;
  count_plain : register_lookup minstretcfg s = Z_to_bv 64 0;
  hart_runs : register_lookup hart_state s = HART_ACTIVE tt;
  hart_map : register_lookup pma_regions s = k03_regions;
  hart_id : register_lookup mhartid s = Z_to_bv 64 0;
  host_absent : register_lookup htif_tohost_base s = None;
  machine_env : register_lookup menvcfg s = Z_to_bv 64 0;
  supervisor_env : register_lookup senvcfg s = Z_to_bv 64 0;
  landing_clear : register_lookup elp s = Z_to_bv 1 0;
  trigger_clear : register_lookup written_trigger_index s = None;
  isa_word : register_lookup misa s = Z_to_bv 64 0x8000000000100100;
  traps_direct : register_lookup medeleg s = Z_to_bv 64 0;
  guests_direct : register_lookup hedeleg s = Z_to_bv 64 0
}.
Record Poised s a (machine mpie : bool) : Prop := {
  poised_hart : Hart s;
  poised_pc : register_lookup PC s = Z_to_bv 64 a;
  poised_mode : register_lookup cur_privilege s = destination machine;
  poised_status : register_lookup mstatus s = status mpie false false false
}.
Local Ltac poised S := destruct S as [[? ? ? ? ? ? ? ? ? ? ? ? ? ?] ? ? ?].
Ltac head_as f := lazymatch goal with |- @Serves ?A ?m ?s ?t ?x ?w ?b ?n =>
  let u := f t in change (@Serves A m s u x w b n) end.
Local Ltac to_check t := eval lazy head beta iota zeta delta -[matching_pma_region is_aligned_paddr pmpCheck
  add_vec_int isRVC update_subrange_vec_dec Z.geb] in t.
Tactic Notation "reads" constr(name) :=
  let r := eval cbv beta in (name : register) in
  lazymatch goal with H : register_lookup r ?s = _ |- Serves _ ?s _ _ _ _ _ =>
    eapply (serves_read _ _ r); [exact H |] end.
(* Run a part of the program by what is already proved of it. *)
Ltac within H :=
  let part := lazymatch type of H with Serves _ _ ?m _ _ _ _ => m end in
  lazymatch goal with |- Serves _ _ ?t _ _ _ _ => lazymatch eval pattern part in t with ?C _ =>
    eapply (serves_in C _ _ part); [intros ? e ?; destruct e; intros []; reflexivity | exact H |];
      cbn [updated List.fold_left] end end.

Lemma fetch_serves mem s a machine mpie w inst n :
  Poised s a machine mpie -> InRam a -> Encodes w inst -> read_le32 mem a = w ->
  Serves mem s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) (destination machine)) None [] [] n ->
  Serves mem s (fetch tt) (F_Base (Z_to_bv 32 w)) [] [bus_event a (Z_to_bv 32 w)] (17 + n).
Proof.
  intros S R [Up Lo _] L G. pose proof (fetchable a R) as F. poised S. set (pc := Z_to_bv 64 a) in *.
  destruct machine; cbn [destination] in *; (eapply serves_as;
    [ do 3 reads PC; rewrite (even _ F); reads PC; rewrite (aligned_bit _ F); reads PC; rewrite (virtual_aligned _ F);
      do 2 reads PC; reads mstatus; reads cur_privilege; reads senvcfg; reads menvcfg; reads senvcfg;
      reads cur_privilege;
      reads pma_regions; change (bits_of_virtaddr (Virtaddr pc)) with pc; rewrite extend_word;
      head_as to_check; rewrite (main_memory _ F); head_as to_check; rewrite (physical_aligned _ F); head_as to_check;
      change (add_vec_int (bits_of_physaddr (Physaddr pc)) (0 * 4)) with (add_vec_int (a := 64) pc 0);
      rewrite (first_part _ F); within G; reads mhartid; head_as to_range;
      lazymatch goal with |- context [if ?c then false else ?e] =>
        replace (if c then false else e) with false by (symmetry; exact (not_device _ F)) end;
      reads htif_tohost_base; head_as to_head; eapply serves_fetch; [exact R | exact L |]; head_as to_check;
      lazymatch goal with |- context [isRVC (subrange_vec_dec ?v 15 0)] =>
        replace v with (Z_to_bv 32 w) by (symmetry; exact Up) end;
      lazymatch goal with |- context [isRVC ?v] =>
        replace (isRVC v) with (Ret false : M bool) by (symmetry; exact Lo) end;
      apply performs_serves, performs_done; reflexivity
    | reflexivity | reflexivity | reflexivity | lia]).
Qed.

Local Ltac to_step t := eval lazy head beta iota zeta delta -[fetch ext_decode execute dispatchInterrupt] in t.
(* The active step of a fetched instruction, given the interrupt decision,
   the check of its address and what its own execution does. *)
Lemma acts mem s a machine mpie w inst res index ws bs d k n :
  Poised s a machine mpie -> InRam a -> Encodes w inst -> read_le32 mem a = w ->
  Serves mem s (dispatchInterrupt (destination machine)) None [] [] d ->
  Serves mem s (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) (destination machine)) None [] [] k ->
  Serves mem (updated [put_reg nextPC (Z_to_bv 64 (a + 4))] s) (execute inst) res ws bs n ->
  match res with ExecuteAs _ => False | _ => True end ->
  Serves mem s (run_hart_active index) (Step_Execute (res, info machine w inst))
    (put_reg nextPC (Z_to_bv 64 (a + 4)) :: ws) (bus_event a (Z_to_bv 32 w) :: bs)
    ((if machine then 31 else 30) + (d + k + n)).
Proof.
  intros S R E L I G Ex As. pose proof (fetch_serves mem s a machine mpie w inst k S R E L G) as Fe.
  destruct E as [_ _ D].
  poised S. destruct machine; cbn [destination] in *; (eapply serves_as;
    [ do 2 reads cur_privilege; within I; reads cur_privilege; reads PC; do 2 reads cur_privilege; try reads mstatus;
      head_as to_step; within Fe; reads PC; reads cur_privilege; reads PC; reads cur_privilege; head_as to_step;
      lazymatch goal with |- context [ext_decode ?v] =>
        replace (ext_decode v) with (Ret inst : M instruction) by (symmetry; exact D) end;
      reads elp; reads PC; eapply serves_write; [exact (add_word a 4) |]; head_as to_step; within Ex;
      destruct res; try contradiction; apply performs_serves, performs_done; unfold info;
      rewrite ?extend_bits, ?reentrant; reflexivity
    | reflexivity | rewrite ?List.app_nil_r; reflexivity | rewrite ?List.app_nil_r; reflexivity | cbn; lia]).
Qed.

(* Whether the deadline has come, as the generated unsigned test decides it. *)
Definition due s : bool := @zopz0zIzJ_u 64 (register_lookup mtimecmp s) (register_lookup mtime s).
Lemma due_exact s : due s =
  (bv_unsigned (register_lookup mtimecmp s) <=? bv_unsigned (register_lookup mtime s)).
Proof.
  change (due s) with (Z.of_N (Z.to_N (bv_unsigned (register_lookup mtimecmp s))) <=?
    Z.of_N (Z.to_N (bv_unsigned (register_lookup mtime s)))).
  rewrite !Z2N.id by apply bv_unsigned_in_range. reflexivity.
Qed.

(* Every call opens with the timer sample and the retirement flag. *)
Definition samples s : list update := [put_reg mip (pending_word (due s)); put_reg minstret_increment true].
Notation opened s := (updated (samples s) s).
Lemma opens_at mem s a machine mpie old index : Poised s a machine mpie -> register_lookup mip s = pending_word old ->
  exists es, Prefix mem s (try_step index false) es (opened s) (Defs.bind (run_hart_active index) after_active) /\
  writes es = samples s /\ buses es = [] /\ List.length es = (if Bool.eqb old (due s) then 12 else 14)%nat.
Proof.
  intros S P. poised S. unfold samples. remember (due s) as q eqn:Q. unfold due in Q.
  destruct old, q; eexists; (split; [
    do 5 (eapply prefix_read; [eassumption || reflexivity |]);
    lazymatch type of Q with ?q = _ => eapply (prefix_write _ _ (R_bitvector_64 mip) (pending_word q)) end;
      [rewrite <- Q; apply bv_eq; reflexivity |];
    repeat (eapply prefix_read; [through_writes |]);
    eapply (prefix_write _ _ (R_bool minstret_increment) true); [destruct machine; reflexivity |];
    eapply prefix_read; [through_writes |]; apply prefix_here
    | split; [reflexivity | split; reflexivity]]).
Qed.

(* One generated call: its opening, its active step and what it does with that
   result. The active result, not the Boolean, decides retirement. *)
Record Turn := { turn_result : Step; turn_writes : list update; turn_buses : list k05_event; turn_count : nat }.
Definition Called mem index s turn : Prop := exists es own last k j,
  (Prefix mem s (try_step index false) es (opened s) (Defs.bind (run_hart_active index) after_active) /\
   writes es = samples s /\ buses es = []) /\
  Serves mem (opened s) (run_hart_active index) (turn_result turn) own (turn_buses turn) k /\
  Serves mem (updated own (opened s)) (after_active (turn_result turn)) false last [] j /\
  turn_writes turn = samples s ++ own ++ last /\ turn_count turn = (List.length es + (k + j))%nat.

Lemma serves_bind {A B} mem s (m : M A) (k : A -> M B) x ws bs n y vs cs j :
  Serves mem s m x ws bs n -> Serves mem (updated ws s) (k x) y vs cs j ->
  Serves mem s (Defs.bind m k) y (ws ++ vs) (bs ++ cs) (n + j).
Proof. apply (serves_in (fun m => Defs.bind m k)). intros ? e ?. destruct e; intros []; reflexivity. Qed.

Lemma called_serves mem index s turn : Called mem index s turn ->
  Serves mem s (try_step index false) false (turn_writes turn) (turn_buses turn) (turn_count turn).
Proof.
  intros (es & own & last & k & j & (P & W & B) & A & L & -> & ->).
  pose proof (serves_after _ _ _ _ _ _ _ _ _ _ P (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ A L)) as H.
  rewrite W, B, List.app_nil_r in H. exact H.
Qed.

(* A call that fetches and executes one instruction, whatever comes of it. *)
Lemma turns_at mem s a machine mpie old w inst res own bs last index d k n j total :
  Poised s a machine mpie -> register_lookup mip s = pending_word old ->
  InRam a -> Encodes w inst -> read_le32 mem a = w ->
  Serves mem (opened s) (dispatchInterrupt (destination machine)) None [] [] d ->
  Serves mem (opened s) (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 (InstructionFetch tt) (destination machine))
    None [] [] k ->
  let r := updated (samples s ++ [put_reg nextPC (Z_to_bv 64 (a + 4))]) s in
  Serves mem r (execute inst) res own bs n -> match res with ExecuteAs _ => False | _ => True end ->
  Serves mem (updated own r) (after_active (Step_Execute (res, info machine w inst))) false last [] j ->
  total = ((if Bool.eqb old (due s) then 12 else 14) + ((if machine then 31 else 30) + (d + k + n) + j))%nat ->
  Called mem index s {| turn_result := Step_Execute (res, info machine w inst);
    turn_writes := samples s ++ (put_reg nextPC (Z_to_bv 64 (a + 4)) :: own) ++ last;
    turn_buses := bus_event a (Z_to_bv 32 w) :: bs; turn_count := total |}.
Proof.
  intros S P R E L I G r Ex N La ->. unfold r in *. rewrite updated_app in Ex, La.
  destruct (opens_at mem s a machine mpie old index S P) as (es & O & W & B & M).
  assert (Poised (opened s) a machine mpie) as S'
    by (poised S; constructor; [constructor |..]; unfold samples; through_writes).
  exists es. do 4 eexists. split; [split; [exact O | split; assumption] |].
  split; [exact (acts mem _ a machine mpie w inst _ index own bs d k n S' R E L I G Ex N) |].
  split; [exact La |]. split; [reflexivity | cbn [turn_count]; rewrite M; lia].
Qed.

Print Assumptions entry_match.
Print Assumptions checks.
Print Assumptions fetch_serves.
Print Assumptions acts.
Print Assumptions due_exact.
Print Assumptions opens_at.
Print Assumptions serves_bind.
Print Assumptions called_serves.
Print Assumptions turns_at.
