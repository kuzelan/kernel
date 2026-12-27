From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Files Steps Round.
From K09 Require Import LoadFiles Loads Access Fault Program.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* K0.7's start state with another vector and with every protection slot off. *)
Definition start_off b v p := updated [put_reg mtvec (Z_to_bv 64 (b + 36));
  put_reg pmpcfg_n (configs 0); put_reg pmpaddr_n (addresses 0)] (start b v p).
Lemma off_stage b v p : Stage b 0 0 (start_off b v p) p b true false.
Proof. constructor; [constructor; [constructor |..] |.. | split]; reflexivity. Qed.
Lemma all_off b v p i : 0 <= i < 64 -> let s := start_off b v p in
  vec_access_dec (register_lookup pmpcfg_n s) i = Z_to_bv 8 0 /\
  vec_access_dec (register_lookup pmpaddr_n s) i = Z_to_bv 64 0.
Proof.
  intros I s. assert (i = Z.of_nat (Z.to_nat i)) as -> by lia. assert (Z.to_nat i < 64)%nat as J by lia.
  revert J. generalize (Z.to_nat i) as k. clear. intros k J.
  do 64 (destruct k as [|k]; [split; reflexivity |]). lia.
Qed.
(* The generated CSR writes accept the preset vector and return address. *)
Lemma off_legal b v p : Allowed b -> let s := start_off b v p in
  legalize_tvec (Z_to_bv 64 0) (register_lookup mtvec s) plat_mtvec_direct_mode_supported
    plat_mtvec_direct_base_alignment_exp plat_mtvec_vectored_mode_supported
    plat_mtvec_vectored_base_alignment_exp = Ret (register_lookup mtvec s) /\
  legalize_xepc (register_lookup mepc s) = Ret (register_lookup mepc s).
Proof.
  intros A s. split; [|exact (proj1 (proj2 (start_legal b v p A)))]. destruct A as (D & L & H).
  change (register_lookup mtvec s) with (Z_to_bv 64 (b + 36)).
  assert (_get_Mtvec_Mode (Z_to_bv 64 (b + 36)) = Z_to_bv 2 0) as E.
  { apply bv_eq. change (bv_unsigned (bv_extract 0 2 (Z_to_bv 64 (b + 36))) = 0).
    rewrite bv_extract_unsigned, word_value by (unfold Word; lia). change (Z.of_N 0) with 0. rewrite Z.shiftr_0_r.
    unfold bv_wrap. change (bv_modulus 2) with 4. Z.to_euclidean_division_equations; lia. }
  unfold legalize_tvec, Mk_Mtvec. rewrite E. change (trapVectorMode_forwards (Z_to_bv 2 0)) with TV_Direct.
  cbv beta iota delta [Defs.bind iMon_bind returnM Defs.returnm plat_mtvec_direct_mode_supported].
  rewrite E. reflexivity.
Qed.
(* An SFENCE.VMA is no instruction of this profile. *)
Lemma fence_illegal : ext_decode (Z_to_bv 32 0x12000073) = Ret (ILLEGAL (Z_to_bv 32 0x12000073)).
Proof. vm_compute. repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal]. Qed.
Lemma illegal_traps mem s : Performs mem s (execute (ILLEGAL (Z_to_bv 32 0x12000073))) (Illegal_Instruction tt) [] [] 0.
Proof. apply performs_done. reflexivity. Qed.

(* The eleven calls. S k is the state after k of them. It is a notation,
   because the kernel compares two names for one state by computing both. *)
Definition program b c v p : list Turn :=
  setup b c (old_instret v) p ++ [last_turn b c (old_cause v) (old_instret v)].
Notation state_after b c v p k := (passed (firstn k (program b c v p)) (start_off b v p)).
Lemma loading_stage b c v p : Stage b (rights c) (b / 4 + 1535) (state_after b c v p 10) true (b + 4100) false true.
Proof. destruct c, p; (constructor; [constructor; [constructor |..] |.. | split]; reflexivity). Qed.
Lemma program_turns b c v p mem : Allowed b -> Carries b c mem -> Turns mem 0 (start_off b v p) (program b c v p).
Proof.
  intros A L.
  assert (forall ts us i s, Turns mem i s ts -> Turns mem (i + Z.of_nat (List.length ts)) (passed ts s) us ->
    Turns mem i s (ts ++ us)) as J.
  { induction ts as [|t ts IH]; intros us i s H K; [replace (i + _) with i in K by (cbn; lia); exact K |].
    destruct H as [H R]. split; [exact H |]. apply IH; [exact R |].
    replace (i + 1 + Z.of_nat (List.length ts)) with (i + Z.of_nat (List.length (t :: ts)))
      by (cbn [List.length]; lia). exact K. }
  apply J; [apply setup_turns; [exact A | exact L | apply off_stage | reflexivity | reflexivity] |].
  split; [|exact Logic.I].
  assert (register_lookup mcause (state_after b c v p 10) = old_cause v) as O by (destruct c, p; reflexivity).
  rewrite <- O. apply load_turn; [exact A | exact L | apply loading_stage | destruct c, p; reflexivity ..].
Qed.

Definition in_page b a := (b + 4096 <=? a) && (a <? b + 8192).
Definition allows c (access : MemoryAccessType mem_payload) :=
  match access, c with InstructionFetch _, _ | Load _, AllowCase => true | _, _ => false end.
Lemma slot_history b c v p k : (k <= 11)%nat ->
  Guarded (if (k <? 6)%nat then 0 else rights c) (if (k <? 4)%nat then 0 else b / 4 + 1535) (state_after b c v p k).
Proof. intro K. do 12 (destruct k as [|k]; [destruct c; split; reflexivity |]). lia. Qed.
(* What the generated check answers in every one of the twelve states. The
   window exists from the configuration write on, and only for User. *)
Theorem installed_access b c v p mem k a access machine :
  Allowed b -> (k <= 11)%nat -> InRam a -> In access [InstructionFetch tt; Load Data; Store Data] ->
  let inside := (6 <=? k)%nat && in_page b a in
  Performs mem (state_after b c v p k) (pmpCheck (Physaddr (Z_to_bv 64 a)) 4 access (destination machine))
    (if machine || (inside && allows c access) then None else Some (fault_of access)) [] [] (if inside then 3 else 78).
Proof.
  intros A K R I inside. pose proof (slot_history b c v p k K) as G.
  assert (Installed b (if (k <? 6)%nat then 0 else rights c) (if (k <? 4)%nat then 0 else b / 4 + 1535)) as J.
  { destruct (Nat.ltb_spec k 6), (Nat.ltb_spec k 4); try lia; [left; reflexivity .. | right].
    split; [destruct c; auto | reflexivity]. }
  pose proof (checks mem _ _ _ _ a access machine A R J G I) as H. unfold inside. rewrite Nat.leb_antisym.
  destruct (Nat.ltb_spec k 6); [exact H |]. cbn [negb andb].
  assert (in_window b (rights c) a = in_page b a) as W by (destruct c; reflexivity). rewrite W in H.
  assert (permits (rights c) access = allows c access) as M
    by (destruct c, I as [<- | [<- | [<- | []]]]; reflexivity).
  rewrite M in H. exact H.
Qed.

(* The data words that the bus returned to loads. *)
Definition load_data (bs : list k05_event) : list Z := List.flat_map (fun e =>
  match e with
  | IEvent (MemRead q) (inl (w, _)) =>
      match q.(MemReq.access_kind) with AK_Read (Read_plain, Load Data) => [bv_unsigned w] | _ => [] end
  | _ => []
  end) bs.

(* Where the program stops. A denied load leaves its result register alone
   and is not counted. *)
Definition stops b c v s : Prop :=
  match c with
  | DenyCase => register_lookup PC s = Z_to_bv 64 (b + 36) /\ register_lookup nextPC s = Z_to_bv 64 (b + 36) /\
      register_lookup cur_privilege s = Machine /\ bv_unsigned (register_lookup mcause s) = 5 /\
      register_lookup mepc s = Z_to_bv 64 (b + 4100) /\ register_lookup mtval s = Z_to_bv 64 (b + 4104) /\
      bv_unsigned (register_lookup mstatus s) = 0x200000000 /\ register_lookup minstret s = count (old_instret v) 10
  | AllowCase => register_lookup PC s = Z_to_bv 64 (b + 4104) /\ register_lookup cur_privilege s = User /\
      bv_unsigned (register_lookup x10 s) = known /\ register_lookup mcause s = old_cause v /\
      register_lookup minstret s = count (old_instret v) 11
  end.
Definition fault_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_Privilege cur_privilege; R_bitvector_64 mstatus;
   R_bitvector_64 mcause; R_bitvector_64 mepc; R_bitvector_64 mtval].
Definition allowed_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_bitvector_64 x10; R_bitvector_64 minstret].
Definition load_changes c := match c with DenyCase => fault_changes | AllowCase => allowed_changes end.
Definition run_count c (pending : bool) :=
  (match c with DenyCase => if pending then 1439 else 1441 | AllowCase => if pending then 1413 else 1415 end)%nat.

Lemma passed_next ts k t s : nth_error ts k = Some t ->
  passed (firstn (S k) ts) s = updated (turn_writes t) (passed (firstn k ts) s).
Proof.
  revert ts s. induction k as [|k IH]; intros [|u ts] s E; try discriminate E.
  - injection E as ->. reflexivity.
  - exact (IH ts _ E).
Qed.
(* No call stores: every bus operation is a fetch or the allowed load. *)
Record Outcome b c mem v p : Prop := {
  each_turn : Turns mem 0 (start_off b v p) (program b c v p);
  whole_run : Completes mem (start_off b v p) (calls 0 11) (List.repeat false 11) (state_after b c v p 11)
    (turns_writes (program b c v p)) (List.concat (map turn_buses (program b c v p))) (run_count c p);
  read_back : let s := state_after b c v p 8 in
    register_lookup x7 s = register_lookup x5 s /\ register_lookup x28 s = register_lookup x6 s /\
    register_lookup x7 s = vec_access_dec (register_lookup pmpaddr_n s) 0 /\
    register_lookup x28 s = zero_extend' (n := 8) 64 (vec_access_dec (register_lookup pmpcfg_n s) 0);
  stopped : stops b c v (state_after b c v p 11);
  load_frame : frame (state_after b c v p 10) (state_after b c v p 11) (load_changes c);
  never_interrupted : forall k, (k < 11)%nat -> Quiet mem (state_after b c v p (S k))
}.
(* Read through the last call first, so that only one state is computed. *)
Local Ltac last_turn_kept := intros r I; cbn [In] in I; repeat destruct I as [<- | I]; try contradiction;
  cbn [turn_writes last_turn denied allowed retirement]; unfold opening, fault_saves;
  cbn [updated List.fold_left List.app projT1 projT2 put_reg];
  repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity]; reflexivity.
Theorem load_outcome b c v p mem : Allowed b -> Carries b c mem -> Outcome b c mem v p.
Proof.
  intros A L. pose proof (program_turns b c v p mem A L) as T. constructor.
  - exact T.
  - pose proof (serves_completes _ _ _ _ _ _ _ (turns_serve mem _ 0 _ T)) as F. rewrite <- passed_updated in F.
    destruct c, p; exact F.
  - destruct c; repeat split; first [reflexivity | apply bv_eq; reflexivity].
  - destruct c; repeat split.
  - rewrite (passed_next (program b c v p) 10 (last_turn b c (old_cause v) (old_instret v)) _ eq_refl).
    apply (updated_frame _ _ _ [R_bitvector_64 mip; R_bool minstret_increment; R_bitvector_64 mtval2;
      R_bitvector_64 mtinst; R_k03_pair_written_event_index written_event_index]).
    + destruct c; intros r I; cbn in I |- *; tauto.
    + destruct c; last_turn_kept.
  - intros k K. do 11 (destruct k as [|k]; [destruct c; apply quiet; reflexivity |]). lia.
Qed.

(* Only the rest looks at the linked files: each gives its entry, its two
   loads and a zero-filled rest of the User page. *)
Definition linked_loads : list (Z * File) :=
  [(load_first_entry, {| machine_bytes := load_first_machine; user_bytes := load_first_user |});
   (load_second_entry, {| machine_bytes := load_second_machine; user_bytes := load_second_user |})].
Definition cell_at f o : option (bv 8) :=
  let code := length_list (machine_bytes f) in let page := length_list (user_bytes f) in
  if (0 <=? o) && (o <? code) then option_map (Z_to_bv 8) (nth_error (machine_bytes f) (Z.to_nat o))
  else if (4096 <=? o) && (o <? 4096 + page) then
    option_map (Z_to_bv 8) (nth_error (user_bytes f) (Z.to_nat (o - 4096)))
  else if (4096 + page <=? o) && (o <? 8192) then Some (Z_to_bv 8 0)
  else None.
Definition Backs b f (mem : ram) : Prop := forall o x, cell_at f o = Some x -> mem (b + o) = x.
Definition backed_over b f (other : ram) : ram :=
  fun a => match cell_at f (a - b) with Some x => x | None => other a end.
Definition word_of f o := read_le32 (fun i => match cell_at f i with Some x => x | None => Z_to_bv 8 0 end) o.
Lemma backed_layout b f other :
  (forall o, 4096 + length_list (user_bytes f) <= o < 8192 -> length_list (machine_bytes f) <= 4096 ->
    cell_at f o = Some (Z_to_bv 8 0)) /\
  (forall o, o < 0 \/ length_list (machine_bytes f) <= o < 4096 \/ 8192 <= o -> length_list (machine_bytes f) <= 4096 ->
    length_list (user_bytes f) <= 4096 -> cell_at f o = None) /\
  Backs b f (backed_over b f other) /\ forall a, cell_at f (a - b) = None -> backed_over b f other a = other a.
Proof.
  assert (0 <= length_list (user_bytes f)) as N by (unfold length_list; lia).
  split; [|split; [|split]].
  1, 2: intros; unfold cell_at; repeat match goal with |- context [(?l <=? ?o) && (?o <? ?u)] =>
    destruct (Z.leb_spec l o), (Z.ltb_spec o u); cbn [andb]; try lia end; reflexivity.
  - intros o x E. unfold backed_over. replace (b + o - b) with o by lia. rewrite E. reflexivity.
  - intros a E. unfold backed_over. rewrite E. reflexivity.
Qed.
Lemma backed_word b f mem o : Backs b f mem ->
  (forall i, In i [0; 1; 2; 3] -> cell_at f (o + i) <> None) -> read_le32 mem (b + o) = word_of f o.
Proof.
  intros P I. unfold word_of.
  assert (forall i, In i [0; 1; 2; 3] ->
    mem (b + o + i) = match cell_at f (o + i) with Some x => x | None => Z_to_bv 8 0 end) as E.
  { intros i J. specialize (I i J). destruct (cell_at f (o + i)) as [x|] eqn:F; [|contradiction].
    rewrite <- Z.add_assoc. exact (P _ _ F). }
  pose proof (E 0 ltac:(cbn; tauto)) as E0. rewrite !Z.add_0_r in E0.
  unfold read_le32. rewrite E0, (E 1), (E 2), (E 3) by (cbn; tauto). reflexivity.
Qed.

(* The bytes select the case. Any third word leaves it undefined. *)
Definition load_case f : option LoadCase :=
  if word_of f 16 =? rights_word DenyCase then Some DenyCase else
  if word_of f 16 =? rights_word AllowCase then Some AllowCase else None.
Lemma load_words b f mem : In (b, f) linked_loads -> Backs b f mem -> exists c,
  load_case f = Some c /\ word_of f 16 = rights_word c /\ Allowed b /\ Carries b c mem.
Proof.
  intros I P. cbn [In linked_loads] in I. destruct I as [I | [I | []]]; injection I as <- <-.
  all: eexists; split; [vm_compute; reflexivity |]; split; [vm_compute; reflexivity |].
  all: split; [unfold Allowed; repeat split; discriminate |].
  all: constructor; match goal with |- read_le32 _ ?a = _ =>
    match a with ?b + ?o => idtac | ?b => rewrite <- (Z.add_0_r b) end end.
  all: rewrite (backed_word _ _ _ _ P); [vm_compute; reflexivity |
    intros i J; cbn [In] in J; repeat destruct J as [<- | J]; [discriminate .. | contradiction]].
Qed.
Theorem linked_outcomes b f v p mem : In (b, f) linked_loads -> Backs b f mem -> exists c,
  load_case f = Some c /\ word_of f 16 = rights_word c /\ Outcome b c mem v p.
Proof.
  intros I P. destruct (load_words b f mem I P) as (c & E & W & A & L). exists c.
  split; [exact E | split; [exact W | exact (load_outcome b c v p mem A L)]].
Qed.

(* What one run of a linked file shows. Each part depends on the file's own
   word, and Denied.v fixes the values for the files as they are. *)
Definition file_loads f := match load_case f with Some AllowCase => [known] | _ => [] end.
Definition file_stop f := match load_case f with Some AllowCase => 4104 | _ => 36 end.
Definition file_x10 f (old : bv 64) := match load_case f with Some AllowCase => Z_to_bv 64 known | _ => old end.
Theorem linked_load b f v p mem : In (b, f) linked_loads -> Backs b f mem -> exists t es,
  serve_run mem (start_off b v p) (calls 0 11) = Some (List.repeat false 11, t, es) /\
  load_data es = file_loads f /\ bv_unsigned (register_lookup PC t) - b = file_stop f /\
  register_lookup x10 t = file_x10 f (register_lookup x10 (start_off b v p)).
Proof.
  intros I P. destruct (load_words b f mem I P) as (c & E & _ & A & L).
  destruct (load_outcome b c v p mem A L) as [_ (es & F & _ & _ & B & _) _ S _ _].
  exists (state_after b c v p 11), es. split; [exact F |]. unfold file_loads, file_stop, file_x10. rewrite E.
  assert (load_data es = load_data (buses es)) as ->.
  { clear. induction es as [|e es IH]; [reflexivity |].
    destruct e as [T o r]. destruct o; try exact IH; unfold buses, load_data in *; cbn.
    all: rewrite <- IH; reflexivity. }
  rewrite B. destruct A as (_ & Lo & Hi). destruct c, S as [S _]; rewrite S, word_value by (unfold Word; lia).
  all: split; [reflexivity | split; [lia | reflexivity]].
Qed.

(* K0.7's witness words. The old cause is an interrupt and the old value is
   nonzero, so a trap that saved nothing would be visible. *)
Definition load_ram b f := backed_over b f (fun _ => Z_to_bv 8 0).
Definition seen_load r :=
  let word := fun q => bv_unsigned (register_lookup (R_bitvector_64 q) r) in
  [word PC; level (register_lookup cur_privilege r); word x5; word x6; word x7; word x10; word x28;
   word minstret; word mcause; word mepc; word mtval].
Theorem load_witness b f p : In (b, f) linked_loads -> exists c,
  let u := b + 4096 in let w := u / 4 + 511 in let r := rights c in
  let at_k := fun k => seen_load (state_after b c trap_words p k) in
  LegalSaves trap_words /\ Backs b f (load_ram b f) /\ load_case f = Some c /\
  Outcome b c (load_ram b f) trap_words p /\
  at_k 9%nat = [u; 0; w; r; w; 10; r; 8; 0x8000000000000007; u; 1] /\
  at_k 10%nat = [u + 4; 0; u; r; w; 10; r; 9; 0x8000000000000007; u; 1] /\
  at_k 11%nat = match c with
    | DenyCase => [b + 36; 3; u; r; w; 10; r; 9; 5; u + 4; u + 8]
    | AllowCase => [u + 8; 0; u; r; w; known; r; 10; 0x8000000000000007; u; 1] end.
Proof.
  intro I. pose proof (proj1 (proj2 (proj2 (backed_layout b f (fun _ => Z_to_bv 8 0))))) as P.
  destruct (linked_outcomes b f trap_words p _ I P) as (c & E & _ & R). exists c.
  split; [cbn; tauto |]. split; [exact P |]. split; [exact E |]. split; [exact R |]. clear - I E.
  cbn [In linked_loads] in I. destruct I as [I | [I | []]]; injection I as <- <-.
  all: destruct c; [|discriminate E] || (destruct c; [discriminate E|]).
  all: destruct p; repeat split; vm_compute; reflexivity.
Qed.

(* Diagnostic evaluation on each linked file. Every field comes from running
   the calls, and none from the predicted states above. *)
Definition masks_interrupt mem s :=
  match serve_run mem s (dispatchInterrupt (register_lookup cur_privilege s)) with
  | Some (None, _, _) => 0 | Some (Some _, _, _) => 1 | None => 2 end.
Definition kind_of (r : ExecutionResult) := match r with Retire_Success tt => 0 | Trap _ => 1 | _ => 2 end.
Fixpoint load_rows mem s index n : list Z :=
  match n with
  | O => []
  | S m =>
    match serve_run mem s (try_step index false), serve_run mem (ready s) (run_hart_active index) with
    | Some (r, t, es), Some (Step_Execute (result, info), _, _) =>
      let word := fun q => bv_unsigned (register_lookup (R_bitvector_64 q) t) in
      [bv_unsigned (register_lookup PC s); level (instr_info_fetch_privilege info);
       bv_unsigned (instr_info_instbits info); kind_of result; word PC; word nextPC;
       level (register_lookup cur_privilege t); word x5; word x6; word x7; word x10; word x28;
       bv_unsigned (vec_access_dec (register_lookup pmpcfg_n t) 0);
       bv_unsigned (vec_access_dec (register_lookup pmpaddr_n t) 0);
       word minstret; word mip; word mstatus; word mcause; word mepc; word mtval; masks_interrupt mem t; flag r;
       Z.of_nat (List.length (writes es)); Z.of_nat (List.length (buses es)); List.hd 0 (load_data es);
       Z.of_nat (List.length es)] ++ load_rows mem t (index + 1) m
    | _, _ => []
    end
  end.
Definition load_summary p := map (fun '(b, f) => b :: bv_unsigned (register_lookup mip (start_off b trap_words p)) ::
  load_rows (load_ram b f) (start_off b trap_words p) 0 11) linked_loads.

Set Printing Depth 10000.
Eval vm_compute in load_summary false.
Eval vm_compute in load_summary true.
Check installed_access.
Check load_outcome.
Check linked_outcomes.
Check linked_load.
Check load_witness.

Print Assumptions off_stage.
Print Assumptions all_off.
Print Assumptions off_legal.
Print Assumptions fence_illegal.
Print Assumptions illegal_traps.
Print Assumptions loading_stage.
Print Assumptions program_turns.
Print Assumptions slot_history.
Print Assumptions installed_access.
Print Assumptions passed_next.
Print Assumptions load_outcome.
Print Assumptions backed_layout.
Print Assumptions backed_word.
Print Assumptions load_words.
Print Assumptions linked_outcomes.
Print Assumptions linked_load.
Print Assumptions load_witness.
