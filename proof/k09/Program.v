From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
From K09 Require Import Loads Access Fault.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* K0.9. Linked code installs one protection window and User tries one load. *)

(* The permission is the only difference between the two admitted programs. *)
Inductive LoadCase := DenyCase | AllowCase.
Definition rights c := match c with DenyCase => 0x1c | AllowCase => 0x1d end.
Definition rights_word c := match c with DenyCase => 0x01c00313 | AllowCase => 0x01d00313 end.

Definition xreg i := Regidx (Z_to_bv 5 i).
Definition next_page := UTYPE (Z_to_bv 20 1, xreg 5, AUIPC).
Definition halve_twice := SHIFTIOP (Z_to_bv 6 2, xreg 5, xreg 5, SRLI).
Definition add_ones := ITYPE (Z_to_bv 12 511, xreg 5, xreg 5, ADDI).
Definition write_address := CSRReg (Z_to_bv 12 0x3b0, xreg 5, xreg 0, CSRRW).
Definition set_rights c := ITYPE (Z_to_bv 12 (rights c), xreg 0, xreg 6, ADDI).
Definition write_rights := CSRReg (Z_to_bv 12 0x3a0, xreg 6, xreg 0, CSRRW).
Definition read_address := CSRReg (Z_to_bv 12 0x3b0, xreg 0, xreg 7, CSRRS).
Definition read_rights := CSRReg (Z_to_bv 12 0x3a0, xreg 0, xreg 28, CSRRS).
Definition this_page := UTYPE (Z_to_bv 20 0, xreg 5, AUIPC).
Local Ltac by_decoding :=
  constructor; vm_compute; repeat first [reflexivity | apply bv_eq; reflexivity | progress f_equal].
Lemma next_page_encodes : Encodes 0x00001297 next_page. Proof. by_decoding. Qed.
Lemma halve_twice_encodes : Encodes 0x0022d293 halve_twice. Proof. by_decoding. Qed.
Lemma add_ones_encodes : Encodes 0x1ff28293 add_ones. Proof. by_decoding. Qed.
Lemma write_address_encodes : Encodes 0x3b029073 write_address. Proof. by_decoding. Qed.
Lemma set_rights_encodes c : Encodes (rights_word c) (set_rights c). Proof. destruct c; by_decoding. Qed.
Lemma write_rights_encodes : Encodes 0x3a031073 write_rights. Proof. by_decoding. Qed.
Lemma read_address_encodes : Encodes 0x3b0023f3 read_address. Proof. by_decoding. Qed.
Lemma read_rights_encodes : Encodes 0x3a002e73 read_rights. Proof. by_decoding. Qed.
Lemma this_page_encodes : Encodes 0x00000297 this_page. Proof. by_decoding. Qed.

Lemma same_slots {T n} (v w : vec T n) : projT1 v = projT1 w -> v = w.
Proof. destruct v as [l P], w as [m Q]. cbn [projT1]. intros <-. f_equal. apply Eqdep_dec.UIP_dec, Nat.eq_dec. Qed.

Local Ltac look := eapply performs_read; [through_writes |].
Local Ltac executed := apply performs_done; reflexivity.
Lemma does_next_page mem s a : register_lookup PC s = Z_to_bv 64 a ->
  Performs mem s (execute next_page) (Retire_Success tt) [put_reg x5 (Z_to_bv 64 (a + 4096))] [] 2.
Proof.
  intro P. look. eapply performs_write; [|executed].
  change (add_vec (n := 64) (Z_to_bv 64 a) (Z_to_bv 64 4096) = Z_to_bv 64 (a + 4096)). apply add_word.
Qed.
Lemma does_this_page mem s a : register_lookup PC s = Z_to_bv 64 a ->
  Performs mem s (execute this_page) (Retire_Success tt) [put_reg x5 (Z_to_bv 64 a)] [] 2.
Proof.
  intro P. look. eapply performs_write; [|executed].
  change (add_vec (n := 64) (Z_to_bv 64 a) (Z_to_bv 64 0) = Z_to_bv 64 a). rewrite add_word, Z.add_0_r. reflexivity.
Qed.
Lemma does_halve_twice mem s v : Word v -> register_lookup x5 s = Z_to_bv 64 v ->
  Performs mem s (execute halve_twice) (Retire_Success tt) [put_reg x5 (Z_to_bv 64 (v / 4))] [] 2.
Proof.
  intros W X. look. eapply performs_write; [|executed].
  transitivity (bv_shiftr (Z_to_bv 64 v) (Z_to_bv 64 2)); [reflexivity |].
  apply bv_eq. rewrite bv_shiftr_unsigned.
  change (Z.shiftr (bv_unsigned (Z_to_bv 64 v)) (bv_unsigned (Z_to_bv 64 2)) = bv_unsigned (Z_to_bv 64 (v / 4))).
  change (bv_unsigned (Z_to_bv 64 2)) with 2.
  rewrite (word_value _ W), Z.shiftr_div_pow2, word_value by (unfold Word in *; Z.to_euclidean_division_equations; lia).
  reflexivity.
Qed.
Lemma does_add_ones mem s v : register_lookup x5 s = Z_to_bv 64 v ->
  Performs mem s (execute add_ones) (Retire_Success tt) [put_reg x5 (Z_to_bv 64 (v + 511))] [] 2.
Proof.
  intro X. look. eapply performs_write; [|executed].
  change (add_vec (n := 64) (Z_to_bv 64 v) (Z_to_bv 64 511) = Z_to_bv 64 (v + 511)). apply add_word.
Qed.
Lemma does_set_rights c mem s :
  Performs mem s (execute (set_rights c)) (Retire_Success tt) [put_reg x6 (Z_to_bv 64 (rights c))] [] 1.
Proof. eapply performs_write; [destruct c; apply bv_eq; reflexivity | executed]. Qed.
(* The generated legalisation keeps an address of at most 54 bits. *)
Lemma address_kept x : 0 <= x < 18014398509481984 ->
  pmpWriteAddr (pmpLocked (Z_to_bv 8 0)) (pmpTORLocked (Z_to_bv 8 0)) (Z_to_bv 64 0) (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof.
  intro X. assert (Word x) as V by (unfold Word; lia).
  transitivity (bv_zero_extend 64 (bv_extract 0 54 (Z_to_bv 64 x))); [reflexivity |].
  apply bv_eq. etransitivity; [|symmetry; exact (word_value x V)].
  rewrite bv_zero_extend_unsigned, bv_extract_unsigned, word_value by first [exact V | discriminate].
  change (Z.of_N 0) with 0. rewrite Z.shiftr_0_r. exact (Z.mod_small _ _ X).
Qed.
Lemma does_write_address mem s x : 0 <= x < 18014398509481984 ->
  register_lookup cur_privilege s = Machine -> register_lookup x5 s = Z_to_bv 64 x ->
  register_lookup pmpcfg_n s = configs 0 -> register_lookup pmpaddr_n s = addresses 0 ->
  Performs mem s (execute write_address) (Retire_Success tt) [put_reg pmpaddr_n (addresses x)] [] 10.
Proof.
  intros B P X C A. do 7 look. eapply performs_write.
  { transitivity (vec_update_dec (addresses 0) 0
      (pmpWriteAddr (pmpLocked (Z_to_bv 8 0)) (pmpTORLocked (Z_to_bv 8 0)) (Z_to_bv 64 0) (Z_to_bv 64 x)));
      [reflexivity |]. rewrite (address_kept x B). apply same_slots. reflexivity. }
  do 2 look. executed.
Qed.
Lemma same_bytes (l m : list (bv 8)) : map (bv_unsigned (n := 8)) l = map (bv_unsigned (n := 8)) m -> l = m.
Proof.
  revert m. induction l as [|x l IH]; intros [|y m]; try discriminate; [reflexivity |].
  intros [= E R]. f_equal; [apply bv_eq; exact E | exact (IH m R)].
Qed.
Local Ltac put_slots := eapply performs_write; [apply same_slots, same_bytes; vm_compute; reflexivity |].
Lemma does_write_rights c mem s :
  register_lookup cur_privilege s = Machine -> register_lookup x6 s = Z_to_bv 64 (rights c) ->
  register_lookup pmpcfg_n s = configs 0 ->
  Performs mem s (execute write_rights) (Retire_Success tt)
    (List.repeat (put_reg pmpcfg_n (configs (rights c))) 8) [] 35.
Proof.
  intros P X C. do 3 look. destruct c; do 8 (do 2 look; put_slots); do 8 look; executed.
Qed.
Lemma does_read_address mem s x :
  register_lookup cur_privilege s = Machine -> register_lookup pmpaddr_n s = addresses x ->
  Performs mem s (execute read_address) (Retire_Success tt) [put_reg x7 (Z_to_bv 64 x)] [] 5.
Proof.
  intros P A. do 2 look. look. look. eapply performs_write; [reflexivity |]. executed.
Qed.
Lemma does_read_rights c mem s :
  register_lookup cur_privilege s = Machine -> register_lookup pmpcfg_n s = configs (rights c) ->
  Performs mem s (execute read_rights) (Retire_Success tt) [put_reg x28 (Z_to_bv 64 (rights c))] [] 11.
Proof.
  intros P A. do 10 look. destruct c; (eapply performs_write; [apply bv_eq; vm_compute; reflexivity |]; executed).
Qed.
(* One place in the program: slot 0 holds permission c for the encoded
   address x and the timer and the enables are as at the start. *)
Record Stage b c x s (p : bool) a (machine mpie : bool) : Prop := {
  stage_poised : Poised s a machine mpie;
  stage_deadline : register_lookup mtimecmp s = Z_to_bv 64 0;
  stage_enables : register_lookup mie s = Z_to_bv 64 0;
  stage_vector : register_lookup mtvec s = Z_to_bv 64 (b + 36);
  stage_pending : register_lookup mip s = pending_word p;
  stage_guard : Guarded c x s
}.
Lemma always_due s : register_lookup mtimecmp s = Z_to_bv 64 0 -> due s = true.
Proof.
  intro D. rewrite due_exact, D. change (bv_unsigned (Z_to_bv 64 0)) with 0. apply Z.leb_le, bv_unsigned_in_range.
Qed.
Lemma nothing_enabled mem s machine : register_lookup mie s = Z_to_bv 64 0 ->
  Performs mem s (dispatchInterrupt (destination machine)) None [] [] 1.
Proof. intro E. look. executed. Qed.

Definition retirement (machine : bool) a next w inst own bs target (count : bv 64) n : Turn := {|
  turn_result := Step_Execute (Retire_Success tt, info machine w inst);
  turn_writes := opening ++ (put_reg nextPC (Z_to_bv 64 next) :: own) ++
    [put_reg PC (Z_to_bv 64 target); put_reg minstret count; put_reg written_event_index None];
  turn_buses := bus_event a (Z_to_bv 32 w) :: bs;
  turn_count := n |}.
Lemma stage_turns mem b c x s p a next machine mpie w inst res own bs last index n j total :
  Allowed b -> Installed b c x -> Stage b c x s p a machine mpie -> InRam a ->
  (if machine then in_window b c a = false else in_window b c a && permits c (InstructionFetch tt) = true) ->
  Encodes w inst -> read_le32 mem a = w -> next = a + 4 ->
  let r := updated (opening ++ [put_reg nextPC (Z_to_bv 64 next)]) s in
  Serves mem r (execute inst) res own bs n -> match res with ExecuteAs _ => False | _ => True end ->
  Serves mem (updated own r) (after_active (Step_Execute (res, info machine w inst))) false last [] j ->
  total = ((if p then 12 else 14) + ((if machine then 110 else 34) + n + j))%nat ->
  Called mem index s {| turn_result := Step_Execute (res, info machine w inst);
    turn_writes := opening ++ (put_reg nextPC (Z_to_bv 64 next) :: own) ++ last;
    turn_buses := bus_event a (Z_to_bv 32 w) :: bs; turn_count := total |}.
Proof.
  intros A I [S D E V P G] R W En L -> r Ex N La ->.
  assert (samples s = opening) as O by (unfold samples; rewrite (always_due s D); reflexivity).
  unfold r in *. rewrite <- O in Ex, La |- *.
  assert (Guarded c x (opened s)) as G' by (destruct G; unfold samples; split; through_writes).
  eapply (turns_at mem s a machine mpie p w inst res own bs last index 1 (if machine then 78 else 3) n j);
    [exact S | exact P | exact R | exact En | exact L | | | exact Ex | exact N | exact La |].
  - apply performs_serves, nothing_enabled. unfold samples. through_writes.
  - apply performs_serves.
    pose proof (checks mem _ b c x a (InstructionFetch tt) machine A R I G' ltac:(cbn; tauto)) as K.
    destruct machine; [rewrite W in K; exact K |]. apply Bool.andb_true_iff in W as [W W']. rewrite W, W' in K. exact K.
  - rewrite (always_due s D). destruct p, machine; cbn [Bool.eqb]; lia.
Qed.
Lemma stage_retires mem b c x s p a next machine mpie w inst own bs target count index n total :
  Allowed b -> Installed b c x -> Stage b c x s p a machine mpie -> InRam a ->
  (if machine then in_window b c a = false else in_window b c a && permits c (InstructionFetch tt) = true) ->
  Encodes w inst -> read_le32 mem a = w -> next = a + 4 ->
  let r := updated (opening ++ [put_reg nextPC (Z_to_bv 64 next)]) s in
  Serves mem r (execute inst) (Retire_Success tt) own bs n ->
  let t := updated own r in
  register_lookup hart_state t = HART_ACTIVE tt -> register_lookup minstret_increment t = true ->
  register_lookup written_trigger_index t = None -> register_lookup nextPC t = Z_to_bv 64 target ->
  successor (register_lookup minstret t) = count ->
  total = ((if p then 22 else 24) + ((if machine then 110 else 34) + n))%nat ->
  Called mem index s (retirement machine a next w inst own bs target count total).
Proof.
  intros A I S R W En L N r Ex t H1 H2 H3 H4 <- ->.
  eapply (stage_turns mem b c x s p a next machine mpie w inst (Retire_Success tt) own bs _ index n 10);
    [exact A | exact I | exact S | exact R | exact W | exact En | exact L | exact N | exact Ex | exact Logic.I | |
     destruct p, machine; lia].
  apply performs_serves.
  exact (retires mem t (destination machine) machine (Z_to_bv 32 w) inst _ _ H1 H2 H3 H4 eq_refl).
Qed.

(* Turns in sequence, each from the exact state the last one left. *)
Fixpoint passed ts s : regstate :=
  match ts with [] => s | t :: rest => passed rest (updated (turn_writes t) s) end.
Fixpoint Turns mem index s ts : Prop :=
  match ts with
  | [] => True
  | t :: rest => Called mem index s t /\ Turns mem (index + 1) (updated (turn_writes t) s) rest
  end.
Definition turns_writes ts := List.concat (map turn_writes ts).
Lemma passed_updated ts s : passed ts s = updated (turns_writes ts) s.
Proof.
  revert s. induction ts as [|t rest IH]; intro s; [reflexivity |].
  cbn [passed]. unfold turns_writes. cbn [map List.concat]. rewrite updated_app. apply IH.
Qed.
Lemma turns_serve mem ts : forall index s, Turns mem index s ts ->
  Serves mem s (calls index (List.length ts)) (map (fun _ => false) ts)
    (turns_writes ts) (List.concat (map turn_buses ts)) (List.list_sum (map turn_count ts)).
Proof.
  induction ts as [|t rest IH]; intros index s H; [apply performs_serves, performs_done; reflexivity |].
  destruct H as [H R]. eapply serves_as.
  - refine (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ (called_serves _ _ _ _ H)
      (serves_bind _ _ _ _ _ _ _ _ _ _ _ _ (IH _ _ R) _)). apply performs_serves, performs_done. reflexivity.
  - reflexivity.
  - unfold turns_writes. cbn [map List.concat]. rewrite List.app_nil_r. reflexivity.
  - rewrite List.app_nil_r. reflexivity.
  - cbn [map List.list_sum List.fold_right]. rewrite Nat.add_0_r. reflexivity.
Qed.

(* The calls up to the load. U/4 is b/4+1024 and the encoded window is 511 more. *)
Definition setup b c n (p : bool) : list Turn :=
  let u := b + 4096 in let w := b / 4 + 1535 in let r := rights c in
  [retirement true b (b + 4) 0x00001297 next_page [put_reg x5 (Z_to_bv 64 u)] [] (b + 4)
     (count n 1) (if p then 134 else 136);
   retirement true (b + 4) (b + 8) 0x0022d293 halve_twice [put_reg x5 (Z_to_bv 64 (b / 4 + 1024))] [] (b + 8)
     (count n 2) 134;
   retirement true (b + 8) (b + 12) 0x1ff28293 add_ones [put_reg x5 (Z_to_bv 64 w)] [] (b + 12) (count n 3) 134;
   retirement true (b + 12) (b + 16) 0x3b029073 write_address [put_reg pmpaddr_n (addresses w)] [] (b + 16)
     (count n 4) 142;
   retirement true (b + 16) (b + 20) (rights_word c) (set_rights c) [put_reg x6 (Z_to_bv 64 r)] [] (b + 20)
     (count n 5) 133;
   retirement true (b + 20) (b + 24) 0x3a031073 write_rights (List.repeat (put_reg pmpcfg_n (configs r)) 8) [] (b + 24)
     (count n 6) 167;
   retirement true (b + 24) (b + 28) 0x3b0023f3 read_address [put_reg x7 (Z_to_bv 64 w)] [] (b + 28) (count n 7) 137;
   retirement true (b + 28) (b + 32) 0x3a002e73 read_rights [put_reg x28 (Z_to_bv 64 r)] [] (b + 32) (count n 8) 143;
   retirement true (b + 32) (b + 36) 0x30200073 (MRET tt) (return_writes u) [] u (count n 9) 156;
   retirement false u (b + 4100) 0x00000297 this_page [put_reg x5 (Z_to_bv 64 u)] [] (b + 4100) (count n 10) 58].
Record Carries b c mem : Prop := {
  at_next : read_le32 mem b = 0x00001297;
  at_halve : read_le32 mem (b + 4) = 0x0022d293;
  at_ones : read_le32 mem (b + 8) = 0x1ff28293;
  at_write_address : read_le32 mem (b + 12) = 0x3b029073;
  at_rights : read_le32 mem (b + 16) = rights_word c;
  at_write_rights : read_le32 mem (b + 20) = 0x3a031073;
  at_read_address : read_le32 mem (b + 24) = 0x3b0023f3;
  at_read_rights : read_le32 mem (b + 28) = 0x3a002e73;
  at_return : read_le32 mem (b + 32) = 0x30200073;
  at_this : read_le32 mem (b + 4096) = 0x00000297;
  at_load : read_le32 mem (b + 4100) = 0x0082a503;
  at_known : read_le32 mem (b + 4104) = known
}.

Local Ltac turn_later := cbn [turn_writes retirement]; unfold opening, return_writes; cbn [List.repeat]; through_writes.
Local Ltac stage_later := constructor; [constructor; [constructor |..] |.. | split]; turn_later.
Local Ltac turn_counts := cbn [turn_writes retirement]; unfold opening, return_writes; cbn [List.repeat];
  cbn [updated List.fold_left List.app projT1 projT2 put_reg];
  repeat first [rewrite register_lookup_set | rewrite irrelevant_register_set by reflexivity];
  etransitivity; [apply (f_equal successor); first [eassumption | reflexivity] | rewrite count_next; f_equal; lia].
Lemma below_window b c o : 0 <= o < 4096 -> in_window b c (b + o) = false.
Proof. intro O. unfold in_window. rewrite (proj2 (Z.leb_gt _ _)) by lia. rewrite Bool.andb_false_r. reflexivity. Qed.
Lemma program_ram b o : Allowed b -> o mod 4 = 0 -> 0 <= o /\ o + 4 <= 8192 -> InRam (b + o).
Proof. intros (D & L & H) M O. split; [lia | Z.to_euclidean_division_equations; lia]. Qed.
Local Ltac by_retiring A I mpie code effect :=
  eapply (stage_retires _ _ _ _ _ _ _ _ _ mpie _ _ _ _ _ _ _ _ _ A I);
    [stage_later | | | exact code | eassumption | lia |
    apply performs_serves; effect | turn_later .. | turn_counts | ];
  first [reflexivity | assumption | apply program_ram; [assumption | reflexivity | lia] | apply below_window; lia |
    match goal with |- context [if ?p then _ else _] => destruct p; reflexivity end].

Lemma setup_turns b c n p s mem index :
  Allowed b -> Carries b c mem -> Stage b 0 0 s p b true false ->
  register_lookup mepc s = Z_to_bv 64 (b + 4096) -> register_lookup minstret s = n ->
  Turns mem index s (setup b c n p).
Proof.
  intros A [] S E C. pose proof A as (D & Lo & Hi).
  assert (Installed b 0 0) as I0 by (left; reflexivity).
  assert (Installed b 0 (b / 4 + 1535)) as I1 by (left; reflexivity).
  assert (Installed b (rights c) (b / 4 + 1535)) as I2 by (right; split; [destruct c; auto | reflexivity]).
  destruct S as [[[] ? ? ?] ? ? ? ? [? ?]].
  assert (minstret_is : register_lookup minstret s = count n 0).
  { rewrite C. unfold count. rewrite Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity. }
  cbn [Turns setup].
  assert (Word b) as W by (unfold Word; lia).
  assert (InRam b /\ in_window b 0 b = false) as [M1 M2]
    by (split; [rewrite <- (Z.add_0_r b); apply program_ram; [exact A | reflexivity | lia] | reflexivity]).
  assert (InRam (b + 4096) /\ in_window b (rights c) (b + 4096) && permits (rights c) (InstructionFetch tt) = true)
    as [U1 U2].
  { split; [apply program_ram; [exact A | reflexivity | lia] |]. unfold in_window.
    rewrite Z.leb_refl, (proj2 (Z.ltb_lt _ _)) by lia. destruct c; reflexivity. }
  assert ((b + 4096) mod 4 = 0) as D' by (Z.to_euclidean_division_equations; lia).
  split; [by_retiring A I0 false next_page_encodes ltac:(apply does_next_page; turn_later) |].
  split; [by_retiring A I0 false halve_twice_encodes ltac:(
    replace (b / 4 + 1024) with ((b + 4096) / 4) by (Z.to_euclidean_division_equations; lia);
    apply does_halve_twice; [unfold Word; lia | turn_later]) |].
  split; [by_retiring A I0 false add_ones_encodes ltac:(
    replace (b / 4 + 1535) with (b / 4 + 1024 + 511) by lia; apply does_add_ones; turn_later) |].
  split; [by_retiring A I0 false write_address_encodes ltac:(
    apply does_write_address; [Z.to_euclidean_division_equations; lia | turn_later ..]) |].
  split; [by_retiring A I1 false (set_rights_encodes c) ltac:(apply does_set_rights) |].
  split; [by_retiring A I1 false write_rights_encodes ltac:(apply does_write_rights; turn_later) |].
  split; [by_retiring A I2 false read_address_encodes ltac:(apply does_read_address; turn_later) |].
  split; [by_retiring A I2 false read_rights_encodes ltac:(apply does_read_rights; turn_later) |].
  split; [by_retiring A I2 false mret_encodes ltac:(apply does_mret; [exact D' | turn_later ..]) |].
  split; [|exact Logic.I].
  by_retiring A I2 true this_page_encodes ltac:(apply does_this_page; turn_later).
Qed.

(* The load, denied or allowed. *)
Definition denied b (old : bv 64) : Turn := {|
  turn_result := Step_Execute (Trap (User, load_fault (b + 4104), Z_to_bv 64 (b + 4100)),
    info false 0x0082a503 load_word);
  turn_writes := opening ++ [put_reg nextPC (Z_to_bv 64 (b + 4104))] ++
    fault_saves (b + 4104) old (Z_to_bv 64 (b + 4100)) ++
    [put_reg nextPC (Z_to_bv 64 (b + 36)); put_reg PC (Z_to_bv 64 (b + 36)); put_reg written_event_index None];
  turn_buses := [bus_event (b + 4100) (Z_to_bv 32 0x0082a503)];
  turn_count := 101 |}.
Definition allowed b n : Turn :=
  retirement false (b + 4100) (b + 4104) 0x0082a503 load_word [put_reg x10 (Z_to_bv 64 known)]
    [load_event (b + 4104) (Z_to_bv 32 known)] (b + 4104) (count n 11) 75.
Definition last_turn b c old n := match c with DenyCase => denied b old | AllowCase => allowed b n end.

Lemma load_turn b c n s mem index :
  Allowed b -> Carries b c mem -> Stage b (rights c) (b / 4 + 1535) s true (b + 4100) false true ->
  register_lookup x5 s = Z_to_bv 64 (b + 4096) -> register_lookup minstret s = count n 10 ->
  Called mem index s (last_turn b c (register_lookup mcause s) n).
Proof.
  intros A L S X C. pose proof A as (D & Lo & Hi).
  assert (InRam (b + 4100) /\ InRam (b + 4096 + 8)) as [R R']
    by (split; [|rewrite <- Z.add_assoc]; apply program_ram; assumption || reflexivity || lia).
  assert (in_window b (rights c) (b + 4100) = true /\ in_window b (rights c) (b + 4096 + 8) = true) as [W W']
    by (split; unfold in_window; rewrite (proj2 (Z.leb_le _ _)), (proj2 (Z.ltb_lt _ _)) by lia;
      destruct c; reflexivity).
  assert (Installed b (rights c) (b / 4 + 1535)) as I by (right; split; [destruct c; auto | reflexivity]).
  assert (samples s = opening) as O
    by (unfold samples; rewrite (always_due s (stage_deadline _ _ _ _ _ _ _ _ S)); reflexivity).
  set (r := updated (opening ++ [put_reg nextPC (Z_to_bv 64 (b + 4104))]) s).
  assert (Stage b (rights c) (b / 4 + 1535) r true (b + 4100) false true) as T.
  { destruct S as [[[] ? ? ?] ? ? ? ? [? ?]]. unfold r. stage_later. }
  pose proof (checks mem r b (rights c) (b / 4 + 1535) (b + 4096 + 8) (Load Data) false A R' I
    (stage_guard _ _ _ _ _ _ _ _ T) ltac:(cbn; tauto)) as K%performs_serves.
  rewrite W' in K. cbn [orb andb destination] in K.
  assert (Loading r (b + 4096) true) as Q.
  { destruct T as [[H ? ? ?] ? ? ? ? ?]. split; [exact H |].
    split; [unfold r; turn_later |]. split; [exact R' | split; assumption]. }
  destruct c; cbn [permits rights Z.testbit Pos.testbit last_turn] in K |- *.
  - pose proof (load_denied mem r _ true _ _ Q (poised_pc _ _ _ _ (stage_poised _ _ _ _ _ _ _ _ T)) K) as Y.
    rewrite <- Z.add_assoc in Y.
    assert (register_lookup mcause s = register_lookup mcause r) as -> by (unfold r; turn_later).
    destruct T as [[H ? P' M'] ? ? V' ? ?].
    eapply (stage_turns mem b _ _ s true (b + 4100) (b + 4104) false true _ load_word _ [] [] _ index _ 38 _ A I S R);
      [rewrite W; reflexivity | exact load_word_encodes | exact (at_load _ _ _ L) | lia | exact Y |
       exact Logic.I | | reflexivity].
    apply (fault_delivered mem r _ _ _ true _ H P' M' V'). Z.to_euclidean_division_equations; lia.
  - pose proof (load_allowed mem r (b + 4096) true 3 Q) as Y. rewrite <- Z.add_assoc in Y, K.
    specialize (Y (at_known _ _ _ L) K).
    destruct S as [[[] ? ? ?] ? ? ? ? [? ?]].
    eapply (stage_retires mem b _ _ s true (b + 4100) (b + 4104) false true _ load_word _ _ _ _ index _ _ A I);
      [stage_later | exact R | rewrite W; reflexivity | exact load_word_encodes |
       exact (at_load _ _ _ L) | lia | exact Y | turn_later .. | turn_counts | reflexivity].
Qed.

Print Assumptions next_page_encodes.
Print Assumptions halve_twice_encodes.
Print Assumptions add_ones_encodes.
Print Assumptions write_address_encodes.
Print Assumptions set_rights_encodes.
Print Assumptions write_rights_encodes.
Print Assumptions read_address_encodes.
Print Assumptions read_rights_encodes.
Print Assumptions this_page_encodes.
Print Assumptions same_slots.
Print Assumptions does_next_page.
Print Assumptions does_this_page.
Print Assumptions does_halve_twice.
Print Assumptions does_add_ones.
Print Assumptions does_set_rights.
Print Assumptions address_kept.
Print Assumptions does_write_address.
Print Assumptions same_bytes.
Print Assumptions does_write_rights.
Print Assumptions does_read_address.
Print Assumptions does_read_rights.
Print Assumptions always_due.
Print Assumptions nothing_enabled.
Print Assumptions stage_turns.
Print Assumptions stage_retires.
Print Assumptions passed_updated.
Print Assumptions turns_serve.
Print Assumptions below_window.
Print Assumptions program_ram.
Print Assumptions setup_turns.
Print Assumptions load_turn.
