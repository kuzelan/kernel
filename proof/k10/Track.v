(* K0.10. The program followed through a small view of the machine state. Each
   step of the view is proved to be one generated call, whatever b is. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d Config.
From K05 Require Import Effects Fixture Entry.
From K06 Require Import Replies Trap.
From K07 Require Import Steps Round.
From K09 Require Import Loads Access Fault Program.
From K10 Require Import Clock Handler.
Import ListNotations Interface.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The instruction at b+24 or at b+32 is the only difference between them. *)
Inductive TimerCase := NormalCase | DropCase | EarlyCase.
Definition return_word c := match c with DropCase => 0x00000013 | _ => 0x34129073 end.
Definition skip_word c := match c with EarlyCase => 0x0040006f | _ => 0x00c0006f end.
Definition skip c := match c with EarlyCase => 4 | _ => 12 end.
Record TimerWords b c mem : Prop := {
  timer_enter : read_le32 mem b = 0x30200073;
  timer_save : read_le32 mem (b + 4) = 0x340292f3;
  timer_why : read_le32 mem (b + 8) = 0x342022f3;
  timer_branch : read_le32 mem (b + 12) = 0x0002cc63;
  timer_read : read_le32 mem (b + 16) = 0x341022f3;
  timer_step : read_le32 mem (b + 20) = 0x00428293;
  timer_return : read_le32 mem (b + 24) = return_word c;
  timer_answer : read_le32 mem (b + 28) = 0x12300513;
  timer_skip : read_le32 mem (b + 32) = skip_word c;
  timer_device : read_le32 mem (b + 36) = 0x020042b7;
  timer_store : read_le32 mem (b + 40) = 0x0052b023;
  timer_restore : read_le32 mem (b + 44) = 0x340022f3;
  timer_leave : read_le32 mem (b + 48) = 0x30200073;
  timer_user : read_le32 mem (b + 4096) = 0x02a00293;
  timer_call : read_le32 mem (b + 4100) = 0x00000073;
  timer_after : read_le32 mem (b + 4104) = 0x00000597;
  timer_stay : read_le32 mem (b + 4108) = 0x0000006f
}.

(* A value is what a register held at the start, a number or a place b+o. *)
Inductive Val := Held (r : register_bitvector_64) | Const (n : Z) | Place (o : Z).
Definition value b s0 v : bv 64 :=
  match v with
  | Held r => register_lookup (R_bitvector_64 r) s0 | Const n => Z_to_bv 64 n | Place o => Z_to_bv 64 (b + o)
  end.
Inductive Slot := InX5 | InX10 | InX11 | InScratch | InEpc | InCause | InTval.
Definition slot_reg sl := match sl with
  | InX5 => x5 | InX10 => x10 | InX11 => x11
  | InScratch => mscratch | InEpc => mepc | InCause => mcause | InTval => mtval
  end.
Definition same_slot (x y : Slot) := match x, y with
  | InX5, InX5 | InX10, InX10 | InX11, InX11
  | InScratch, InScratch | InEpc, InEpc | InCause, InCause | InTval, InTval => true
  | _, _ => false
  end.
Record View := {
  spot : Z; low : bool;  (* PC is b+spot. Low is User mode. *)
  holds : Slot -> Val;
  moved : bool; ticked : bool; pends : bool;  (* Deadline moved, clock advanced, pending bit as last sampled. *)
  retirements : Z
}.
Definition expired w := ticked w && negb (moved w).
Definition stepped w user o := {| spot := o; low := user; holds := holds w; moved := moved w; ticked := ticked w;
  pends := expired w; retirements := retirements w + 1 |}.
Definition with_value w sl v := {| spot := spot w; low := low w;
  holds := fun other => if same_slot sl other then v else holds w other;
  moved := moved w; ticked := ticked w; pends := pends w; retirements := retirements w |}.
Definition with_moved w := {| spot := spot w; low := low w; holds := holds w; moved := true; ticked := ticked w;
  pends := pends w; retirements := retirements w |}.
Definition with_tick w := {| spot := spot w; low := low w; holds := holds w; moved := moved w; ticked := true;
  pends := pends w; retirements := retirements w |}.
Definition trapped_with w cause bit := with_value (with_value (with_value {| spot := 4; low := false; holds := holds w;
  moved := moved w; ticked := ticked w; pends := bit; retirements := retirements w |}
  InEpc (Place (spot w))) InCause (Const cause)) InTval (Const 0).

(* What one call does: an instruction with its own writes, their cost and the
   view it leaves, the ECALL, or the timer interrupt. *)
Record Deed := { deed_word : Z; deed_code : instruction; deed_own : Z -> regstate -> list update; deed_cost : nat;
  deed_after : View }.
Inductive Event := Retires (d : Deed) | Asks | TimerTaken.
Definition aligned_place v := match v with Place o => if o mod 4 =? 0 then Some o else None | _ => None end.
Definition number v := match v with Const n => n | _ => 0 end.
Definition instruction_at c w : option Event :=
  let deed word code cost after own := Some (Retires {| deed_word := word; deed_code := code; deed_own := own;
    deed_cost := cost; deed_after := after |}) in
  let on := stepped w (low w) in
  let v5 := holds w InX5 in let scratch := holds w InScratch in let cause := holds w InCause in
  let mret := match aligned_place (holds w InEpc) with
    | Some o => deed 0x30200073 (MRET tt) 24%nat (stepped w true o) (fun b _ => return_writes (b + o))
    | None => None end in
  match spot w with
  | 0 | 48 => mret
  | 4 => deed 0x340292f3 save_x5 7%nat (with_value (with_value (on 8) InX5 scratch) InScratch v5)
      (fun b s0 => [put_reg mscratch (value b s0 v5); put_reg x5 (value b s0 scratch)])
  | 8 => deed 0x342022f3 read_cause 4%nat (with_value (on 12) InX5 cause) (fun b s0 => [put_reg x5 (value b s0 cause)])
  | 12 => if number v5 =? 8 then deed 0x0002cc63 if_interrupt 1%nat (on 16) (fun _ _ => []) else
      if number v5 =? timer_cause then deed 0x0002cc63 if_interrupt 3%nat (on 36)
        (fun b _ => [put_reg nextPC (Z_to_bv 64 (b + 36))]) else None
  | 16 => match aligned_place (holds w InEpc) with
      | Some o => deed 0x341022f3 read_return 4%nat (with_value (on 20) InX5 (Place o))
          (fun b _ => [put_reg x5 (Z_to_bv 64 (b + o))])
      | None => None end
  | 20 => match aligned_place v5 with
      | Some o => deed 0x00428293 step_return 2%nat (with_value (on 24) InX5 (Place (o + 4)))
          (fun b _ => [put_reg x5 (Z_to_bv 64 (b + (o + 4)))])
      | None => None end
  | 24 => match c, aligned_place v5 with
      | DropCase, _ => deed 0x00000013 do_nothing 0%nat (on 28) (fun _ _ => [])
      | _, Some o => deed 0x34129073 write_return 4%nat (with_value (on 28) InEpc (Place o))
          (fun b _ => [put_reg mepc (Z_to_bv 64 (b + o))])
      | _, None => None end
  | 28 => deed 0x12300513 set_result 1%nat (with_value (on 32) InX10 (Const 291))
      (fun _ _ => [put_reg x10 (Z_to_bv 64 291)])
  | 32 => deed (skip_word c) (jump_by (skip c)) 3%nat (on (32 + skip c))
      (fun b _ => [put_reg nextPC (Z_to_bv 64 (b + (32 + skip c)))])
  | 36 => deed 0x020042b7 timer_address 1%nat (with_value (on 40) InX5 (Const final_deadline))
      (fun _ _ => [put_reg x5 (Z_to_bv 64 final_deadline)])
  | 40 => if number v5 =? final_deadline then deed 0x0052b023 move_deadline 175%nat (with_moved (on 44))
        (fun _ _ => [put_reg mtimecmp (Z_to_bv 64 final_deadline)]) else None
  | 44 => deed 0x340022f3 restore_x5 4%nat (with_value (on 48) InX5 scratch)
      (fun b s0 => [put_reg x5 (value b s0 scratch)])
  | 4096 => deed 0x02a00293 set_x5 1%nat (with_value (on 4100) InX5 (Const 42))
      (fun _ _ => [put_reg x5 (Z_to_bv 64 42)])
  | 4100 => Some Asks
  | 4104 => deed 0x00000597 own_address 2%nat (with_value (on 4108) InX11 (Place 4104))
      (fun b _ => [put_reg x11 (Z_to_bv 64 (b + 4104))])
  | 4108 => deed 0x0000006f (jump_by 0) 3%nat (on 4108) (fun b _ => [put_reg nextPC (Z_to_bv 64 (b + 4108))])
  | _ => None
  end.
Definition happens c w : option Event :=
  if negb (Bool.eqb (low w) (4096 <=? spot w)) then None else
  if low w && expired w then Some TimerTaken else instruction_at c w.
Definition after_event w e : View := match e with
  | Retires d => deed_after d
  | Asks => trapped_with w 8 (expired w)
  | TimerTaken => trapped_with w timer_cause true
  end.

(* Fixed facts of the start state and what may change. The deadline is d and
   the clock reads d-1 until the one tick. *)
Record Ground b d s0 : Prop := {
  ground_hart : Hart s0;
  ground_enables : register_lookup mie s0 = timer_only;
  ground_vector : register_lookup mtvec s0 = Z_to_bv 64 (b + 4);
  ground_guard : Guarded 0x1c (b / 4 + 1535) s0;
  ground_cycles : register_lookup mcyclecfg s0 = Z_to_bv 64 0;
  ground_secure : register_lookup mseccfg s0 = Z_to_bv 64 0;
  ground_deadline : 1 <= d <= final_deadline
}.
Definition timer_changes :=
  [R_bitvector_64 PC; R_bitvector_64 nextPC; R_Privilege cur_privilege; R_bitvector_64 mstatus; R_bitvector_64 mip;
   R_bool minstret_increment; R_bitvector_64 minstret; R_bitvector_64 mcause; R_bitvector_64 mtval;
   R_bitvector_64 mtval2; R_bitvector_64 mtinst; R_bitvector_64 mepc; R_bitvector_64 mscratch; R_bitvector_64 x5;
   R_bitvector_64 x10; R_bitvector_64 x11; R_bitvector_64 mtimecmp; R_bitvector_64 mtime; R_bitvector_64 mcycle;
   R_k03_pair_written_event_index written_event_index].
Record Tracked b d w s0 s : Prop := {
  tracked_pc : register_lookup PC s = Z_to_bv 64 (b + spot w);
  tracked_mode : register_lookup cur_privilege s = destination (negb (low w));
  tracked_status : register_lookup mstatus s = status (low w) false false false;
  tracked_values : forall sl, register_lookup (R_bitvector_64 (slot_reg sl)) s = value b s0 (holds w sl);
  tracked_deadline : register_lookup mtimecmp s = Z_to_bv 64 (if moved w then final_deadline else d);
  tracked_time : register_lookup mtime s = Z_to_bv 64 (if ticked w then d else d - 1);
  tracked_cycles : register_lookup mcycle s =
    if ticked w then one_more (register_lookup mcycle s0) else register_lookup mcycle s0;
  tracked_pending : register_lookup mip s = pending_word (pends w);
  tracked_count : register_lookup minstret s = count (register_lookup minstret s0) (retirements w);
  tracked_rest : frame s0 s timer_changes
}.
(* Whether a register is in a list. tauto and intuition would search the whole
   context, which holds all 83 externals in the universal recheck. *)
Ltac unlisted := let J := fresh in intro J; cbn in J; repeat destruct J as [J | J];
  first [discriminate J | contradiction J].
Ltac listed J := cbn in J |- *; repeat destruct J as [J | J]; try contradiction J; repeat first [left; exact J | right].
Lemma tracked_ground b d w s0 s : Ground b d s0 -> Tracked b d w s0 s ->
  Poised s (b + spot w) (negb (low w)) (low w) /\ register_lookup mie s = timer_only /\
  register_lookup mtvec s = Z_to_bv 64 (b + 4) /\ Guarded 0x1c (b / 4 + 1535) s /\
  register_lookup mcyclecfg s = Z_to_bv 64 0 /\ register_lookup mseccfg s = Z_to_bv 64 0.
Proof.
  intros [[] E V [G1 G2] C Q D] T. pose proof (tracked_rest _ _ _ _ _ T) as F.
  assert (forall r, ~ In r timer_changes -> register_lookup r s = register_lookup r s0) as K by exact F.
  destruct T. repeat split; try assumption; (etransitivity; [apply K | eassumption]); unlisted.
Qed.
Lemma due_tracked b d w s0 s : Ground b d s0 -> Tracked b d w s0 s -> (ticked w = true -> d < final_deadline) ->
  due s = expired w.
Proof.
  intros G T O. pose proof (ground_deadline _ _ _ G) as D.
  rewrite due_exact, (tracked_deadline _ _ _ _ _ T), (tracked_time _ _ _ _ _ T).
  unfold expired, final_deadline in *. destruct (moved w), (ticked w); try specialize (O eq_refl);
    rewrite !word_value by (unfold Word; lia); cbn [andb negb]; first [apply Z.leb_le | apply Z.leb_gt]; lia.
Qed.
Lemma frame_later s0 s ws changed : frame s0 s changed -> (forall r, In r (map (@projT1 _ _) ws) -> In r changed) ->
  frame s0 (updated ws s) changed.
Proof. intros F I r N. rewrite updated_elsewhere; [exact (F r N) | intro J; exact (N (I r J))]. Qed.

Definition sample_writes (bit : bool) : list update :=
  [put_reg mip (pending_word bit); put_reg minstret_increment true].
Definition vectored b : list update :=
  [put_reg nextPC (Z_to_bv 64 (b + 4)); put_reg PC (Z_to_bv 64 (b + 4)); put_reg written_event_index None].
Definition turn_of b s0 w e : Turn :=
  let pc := Z_to_bv 64 (b + spot w) in let old := value b s0 (holds w InCause) in
  let sampling := if Bool.eqb (pends w) (expired w) then 0%nat else 2%nat in
  match e with
  | Retires d => {|
      turn_result := Step_Execute (Retire_Success tt, info (negb (low w)) (deed_word d) (deed_code d));
      turn_writes := sample_writes (expired w) ++ (put_reg nextPC (Z_to_bv 64 (b + spot w + 4)) :: deed_own d b s0) ++
        [put_reg PC (Z_to_bv 64 (b + spot (deed_after d)));
         put_reg minstret (count (register_lookup minstret s0) (retirements w + 1)); put_reg written_event_index None];
      turn_buses := [bus_event (b + spot w) (Z_to_bv 32 (deed_word d))];
      turn_count := (if low w then 59 else 136) + sampling + deed_cost d |}
  | Asks => {|
      turn_result := Step_Execute (Trap (User, case_context EcallCase false, pc), info false 0x00000073 (ECALL tt));
      turn_writes := sample_writes (expired w) ++ [put_reg nextPC (Z_to_bv 64 (b + spot w + 4))] ++
        call_saves old pc ++ vectored b;
      turn_buses := [bus_event (b + spot w) (Z_to_bv 32 0x00000073)];
      turn_count := 90 + sampling |}
  | TimerTaken => {|
      turn_result := Step_Pending_Interrupt (I_M_Timer, Machine);
      turn_writes := sample_writes true ++ timer_saves old pc ++ vectored b;
      turn_buses := [];
      turn_count := 55 + sampling |}
  end.

(* Fetch, decision and checks are the same for every instruction. *)
Definition ready_at b s w := updated (sample_writes (expired w) ++ [put_reg nextPC (Z_to_bv 64 (b + spot w + 4))]) s.
Lemma tracked_turns b d w s0 s mem word inst res own last index n j :
  Allowed b -> Ground b d s0 -> Tracked b d w s0 s -> (ticked w = true -> d < final_deadline) ->
  low w = (4096 <=? spot w) -> low w && expired w = false -> InRam (b + spot w) -> spot w < 8192 ->
  Encodes word inst -> read_le32 mem (b + spot w) = word ->
  Serves mem (ready_at b s w) (execute inst) res own [] n -> match res with ExecuteAs _ => False | _ => True end ->
  Serves mem (updated own (ready_at b s w))
    (after_active (Step_Execute (res, info (negb (low w)) word inst))) false last [] j ->
  Called mem index s {| turn_result := Step_Execute (res, info (negb (low w)) word inst);
    turn_writes := sample_writes (expired w) ++ (put_reg nextPC (Z_to_bv 64 (b + spot w + 4)) :: own) ++ last;
    turn_buses := [bus_event (b + spot w) (Z_to_bv 32 word)];
    turn_count := (if low w then 49 else 126) + (if Bool.eqb (pends w) (expired w) then 0 else 2) + n + j |}.
Proof.
  intros A G T O Side Free R B En L Ex N La.
  destruct (tracked_ground b d w s0 s G T) as (P & E & V & Gu & _). pose proof (due_tracked b d w s0 s G T O) as D.
  assert (samples s = sample_writes (expired w)) as Sa by (unfold samples; rewrite D; reflexivity).
  assert (Installed b 0x1c (b / 4 + 1535)) as I by (right; auto).
  assert (Guarded 0x1c (b / 4 + 1535) (opened s)) as Gu' by (destruct Gu; unfold samples; split; through_writes).
  unfold ready_at in *. rewrite <- Sa in Ex, La |- *.
  eapply (turns_at mem s (b + spot w) (negb (low w)) (low w) (pends w) word inst res own [] last index
    (if low w then 4 else 5) (if low w then 3 else 78) n j);
    [exact P | exact (tracked_pending _ _ _ _ _ T) | exact R | exact En | exact L | | |
     exact Ex | exact N | exact La |].
  - apply performs_serves. pose proof (not_delivered mem (opened s) (negb (low w)) (low w) (due s)) as K.
    destruct P as [[] _ _ St]. rewrite D in *. destruct (low w); cbn [negb] in *; apply K; unfold samples; rewrite ?D;
      try through_writes; [right; exact Free | left; reflexivity].
  - apply performs_serves.
    pose proof (checks mem _ b 0x1c (b / 4 + 1535) (b + spot w) (InstructionFetch tt) (negb (low w)) A R I Gu'
      ltac:(cbn; tauto)) as K.
    assert (in_window b 0x1c (b + spot w) = low w) as W.
    { rewrite Side. unfold in_window. cbn [Z.eqb negb andb]. destruct (Z.leb_spec 4096 (spot w));
        [rewrite (proj2 (Z.leb_le _ _)), (proj2 (Z.ltb_lt _ _)) by lia |
         rewrite (proj2 (Z.leb_gt _ _)) by lia]; reflexivity. }
    rewrite W in K. destruct (low w); exact K.
  - rewrite D. destruct (pends w), (expired w), (low w); cbn [Bool.eqb negb]; lia.
Qed.

(* What an instruction may touch besides the bookkeeping of a call. *)
Definition plain (u : update) := match projT1 u with
  | R_bitvector_64 r => match r with PC | minstret | mip | mtime | mcycle => false | _ => true end
  | R_Privilege cur_privilege => true | _ => false end.
Lemma retires_tracked b d w s0 s mem deed index :
  Allowed b -> Ground b d s0 -> Tracked b d w s0 s -> (ticked w = true -> d < final_deadline) ->
  low w = (4096 <=? spot w) -> low w && expired w = false -> InRam (b + spot w) -> spot w < 8192 ->
  Encodes (deed_word deed) (deed_code deed) -> read_le32 mem (b + spot w) = deed_word deed ->
  Serves mem (ready_at b s w) (execute (deed_code deed)) (Retire_Success tt) (deed_own deed b s0) []
    (deed_cost deed) ->
  forallb plain (deed_own deed b s0) = true ->
  register_lookup nextPC (updated (deed_own deed b s0) (ready_at b s w)) = Z_to_bv 64 (b + spot (deed_after deed)) ->
  Called mem index s (turn_of b s0 w (Retires deed)).
Proof.
  intros A G T O Side Free R B En L Ex Pl Nx.
  assert (forall r, In r (map (@projT1 _ _) (deed_own deed b s0)) ->
    plain (existT r (register_lookup r s)) = true) as Q.
  { intros r I. apply in_map_iff in I as (u & <- & I). exact (proj1 (forallb_forall _ _) Pl u I). }
  assert (forall r, plain (existT r (register_lookup r s)) = false ->
    register_lookup r (updated (deed_own deed b s0) (ready_at b s w)) = register_lookup r (ready_at b s w)) as K.
  { intros r N. apply updated_elsewhere. intro I. rewrite (Q r I) in N. discriminate N. }
  destruct (tracked_ground b d w s0 s G T) as ([[] _ _ _] & _).
  assert (successor (register_lookup minstret (updated (deed_own deed b s0) (ready_at b s w))) =
    count (register_lookup minstret s0) (retirements w + 1)) as C.
  { rewrite <- count_next. f_equal. rewrite K by reflexivity. pose proof (tracked_count _ _ _ _ _ T).
    unfold ready_at, sample_writes. through_writes. }
  pose proof (retires mem (updated (deed_own deed b s0) (ready_at b s w)) (destination (negb (low w))) (negb (low w))
    (Z_to_bv 32 (deed_word deed)) (deed_code deed) _ _
    ltac:(rewrite K by reflexivity; unfold ready_at, sample_writes; through_writes)
    ltac:(rewrite K by reflexivity; unfold ready_at, sample_writes; through_writes)
    ltac:(rewrite K by reflexivity; unfold ready_at, sample_writes; through_writes) Nx eq_refl) as La%performs_serves.
  rewrite C in La.
  pose proof (tracked_turns b d w s0 s mem _ _ _ _ _ index _ _ A G T O Side Free R B En L Ex Logic.I La) as H.
  unfold turn_of. cbv zeta. set (m := if Bool.eqb (pends w) (expired w) then 0%nat else 2%nat) in *.
  replace ((if low w then 59 else 136) + m + deed_cost deed)%nat with
    ((if low w then 49 else 126) + m + deed_cost deed + 10)%nat by (destruct (low w); lia). exact H.
Qed.

Lemma aligned_value b v o : Allowed b -> aligned_place v = Some o -> v = Place o /\ (b + o) mod 4 = 0.
Proof.
  intros (D & _) P. destruct v; try discriminate. cbn in P. destruct (Z.eqb_spec (o0 mod 4) 0); [|discriminate].
  injection P as <-. split; [reflexivity | Z.to_euclidean_division_equations; lia].
Qed.
Lemma spots c w e : instruction_at c w = Some e ->
  In (spot w) [0; 4; 8; 12; 16; 20; 24; 28; 32; 36; 40; 44; 48; 4096; 4100; 4104; 4108].
Proof.
  intro H. unfold instruction_at in H. destruct (spot w) as [|p|p]; [cbn; auto | | discriminate].
  repeat match goal with p : positive |- _ => destruct p; try discriminate H end;
    cbn; repeat first [left; reflexivity | right].
Qed.
(* One case for each instruction that the program can stand at. *)
Local Ltac at_each_spot I Side H :=
  cbn [In] in I; repeat destruct I as [I | I]; try contradiction; symmetry in I; rewrite I in H, Side;
  cbn [Z.leb Z.compare Pos.compare Pos.compare_cont] in Side; cbv beta iota zeta in H.
Local Ltac takes_place A H V o D := lazymatch type of H with match aligned_place ?v with _ => _ end = _ =>
  let P := fresh in let X := fresh in destruct (aligned_place v) as [o|] eqn:P; [|discriminate H];
  destruct (aligned_value _ _ o A P) as [X D]; rewrite X in V; cbn [value] in V end.
Local Ltac look_up := unfold ready_at, sample_writes; through_writes.
Local Ltac made Step I H enc word tac :=
  injection H as <-; apply Step;
  [enc | rewrite I; first [exact word | rewrite Z.add_0_r; exact word] |
   cbn [deed_own deed_code deed_cost]; tac | reflexivity |
   cbn [deed_own deed_after spot stepped with_value with_moved]; unfold return_writes; cbn [List.app];
   etransitivity; [look_up | first [reflexivity | rewrite I; f_equal; lia]]].
Lemma one_call b c d w s0 s mem e index :
  Allowed b -> TimerWords b c mem -> Ground b d s0 -> Tracked b d w s0 s ->
  (ticked w = true -> d < final_deadline) -> happens c w = Some e -> Called mem index s (turn_of b s0 w e).
Proof.
  intros A L G T O H. unfold happens in H. destruct (Bool.eqb (low w) (4096 <=? spot w)) eqn:Side; [|discriminate].
  apply Bool.eqb_prop in Side. destruct (tracked_ground b d w s0 s G T) as (P & E & V & Gu & _ & Q).
  pose proof (tracked_values _ _ _ _ _ T) as Vals. pose proof (tracked_pc _ _ _ _ _ T) as Pc.
  assert ((b + 4) mod 4 = 0 /\ Word (b + 4)) as [D4 W4]
    by (destruct A as (A & Lo & Hi); split; [Z.to_euclidean_division_equations; lia | unfold Word; lia]).
  destruct (low w && expired w) eqn:Free.
  - injection H as <-. apply andb_prop in Free as [U X]. rewrite U in P. cbn [negb] in P.
    pose proof (due_tracked b d w s0 s G T O) as D. rewrite X in D.
    pose proof (interrupts mem s _ (b + 4) index (pends w) P (tracked_pending _ _ _ _ _ T) D E V D4) as K.
    unfold timer_writes, samples in K. rewrite D, (Vals InCause : register_lookup mcause s = _), Pc in K.
    unfold turn_of. rewrite X. destruct (pends w); exact K.
  - pose proof (spots c w e H) as I.
    assert (InRam (b + spot w) /\ spot w < 8192) as [R B].
    { pose proof (fun o => program_ram b o A) as Ram. clear - Ram I. cbn [In] in I.
      repeat destruct I as [<- | I]; try contradiction; (split; [apply Ram; [reflexivity | lia] | lia]). }
    pose proof (fun x => retires_tracked b d w s0 s mem x index A G T O Side Free R B) as Step.
    pose proof (fun word inst res own last n j =>
      tracked_turns b d w s0 s mem word inst res own last index n j A G T O Side Free R B) as Turned.
    assert (forall r, ~ In r [R_bitvector_64 mip; R_bool minstret_increment; R_bitvector_64 nextPC] ->
      register_lookup r (ready_at b s w) = register_lookup r s) as Same
      by (intros r N; unfold ready_at, sample_writes; apply updated_elsewhere; cbn in N |- *; tauto).
    assert (forall sl, register_lookup (R_bitvector_64 (slot_reg sl)) (ready_at b s w) = value b s0 (holds w sl))
      as Now by (intro sl; rewrite <- Vals; apply Same; destruct sl; unlisted).
    pose proof (Now InX5) as V5. pose proof (Now InEpc) as Ve. pose proof (Now InCause) as Vc.
    pose proof (Now InScratch) as Vs. cbn [slot_reg] in V5, Ve, Vc, Vs.
    pose proof (tracked_mode _ _ _ _ _ T) as Mode. rewrite <- Same in Mode by unlisted.
    rewrite <- Same in Pc by unlisted.
    destruct L as [L0 L4 L8 L12 L16 L20 L24 L28 L32 L36 L40 L44 L48 M0 M4 M8 M12].
    destruct P as [[] _ _ St]. unfold instruction_at in H.
    at_each_spot I Side H; rewrite Side in *; rewrite I in Pc; cbn [negb destination] in *.
    + takes_place A H Ve o D.
      made Step I H ltac:(exact mret_encodes) L0
        ltac:(apply performs_serves, does_mret; [exact D | exact Mode | look_up | look_up | exact Ve]).
    + made Step I H ltac:(exact save_x5_encodes) L4
        ltac:(rewrite <- V5, <- Vs; apply performs_serves, does_save_x5; exact Mode).
    + made Step I H ltac:(exact read_cause_encodes) L8
        ltac:(rewrite <- Vc; apply performs_serves, does_read_cause; exact Mode).
    + assert (InRam (b + 12 + 24)) as R'
        by (rewrite <- Z.add_assoc; apply program_ram; [exact A | reflexivity | lia]).
      destruct (holds w InX5) as [r | n | o]; [discriminate H | cbn [number] in H | discriminate H]. cbn [value] in V5.
      destruct (Z.eqb_spec n 8) as [N | _]; [rewrite N in V5 |
        destruct (Z.eqb_spec n timer_cause) as [N | _]; [rewrite N in V5 | discriminate H]].
      * made Step I H ltac:(exact if_interrupt_encodes) L12
          ltac:(exact (performs_serves _ _ _ _ _ _ _ (does_branch mem _ _ false R' Pc V5))).
      * made Step I H ltac:(exact if_interrupt_encodes) L12
          ltac:(change 36 with (12 + 24); rewrite Z.add_assoc;
                exact (performs_serves _ _ _ _ _ _ _ (does_branch mem _ _ true R' Pc V5))).
    + takes_place A H Ve o D.
      made Step I H ltac:(exact read_return_encodes) L16 ltac:(apply performs_serves, does_read_return; assumption).
    + takes_place A H V5 o D.
      made Step I H ltac:(exact step_return_encodes) L20
        ltac:(rewrite Z.add_assoc; apply performs_serves, does_step_return; assumption).
    + destruct c;
        [| made Step I H ltac:(exact do_nothing_encodes) L24 ltac:(apply performs_serves, does_nothing) |];
        (takes_place A H V5 o D; made Step I H ltac:(exact write_return_encodes) L24
          ltac:(apply performs_serves, does_write_return; assumption)).
    + made Step I H ltac:(exact set_result_encodes) L28 ltac:(apply performs_serves, does_set_result).
    + assert (InRam (b + 32 + skip c)) as R'
        by (rewrite <- Z.add_assoc; destruct c; apply program_ram; first [exact A | reflexivity | cbn [skip]; lia]).
      made Step I H ltac:(destruct c; first [exact jump_over_encodes | exact jump_early_encodes]) L32
        ltac:(rewrite Z.add_assoc; apply performs_serves, does_jump; [destruct c; cbn; auto | exact R' | exact Pc]).
    + made Step I H ltac:(exact timer_address_encodes) L36 ltac:(apply performs_serves, does_timer_address).
    + destruct (Z.eqb_spec (number (holds w InX5)) final_deadline) as [N | _]; [|discriminate H].
      destruct (holds w InX5) as [r | n | o]; [discriminate N | cbn [number] in N; rewrite N in V5 | discriminate N].
      destruct Gu as [G1 G2].
      made Step I H ltac:(exact move_deadline_encodes) L40
        ltac:(apply (moves_deadline mem _ b); [exact A | split | constructor | exact Mode | | exact V5 | ];
          (rewrite Same by unlisted); assumption).
    + made Step I H ltac:(exact restore_x5_encodes) L44
        ltac:(rewrite <- Vs; apply performs_serves, does_restore_x5; exact Mode).
    + takes_place A H Ve o D.
      made Step I H ltac:(exact mret_encodes) L48
        ltac:(apply performs_serves, does_mret; [exact D | exact Mode | look_up | look_up | exact Ve]).
    + made Step I H ltac:(exact set_x5_encodes) M0 ltac:(apply performs_serves, does_set_x5).
    + injection H as <-.
      assert (Hart (ready_at b s w)) as Ha
        by (constructor; (rewrite Same by unlisted); assumption).
      rewrite <- Same in St, V by unlisted.
      pose proof (saved_values false true false false false mem _
        (user_traps _ true (b + 4) Ha Mode St V D4 W4)) as [Ex%performs_serves _].
      pose proof (call_delivered mem _ (register_lookup PC (ready_at b s w)) (b + 4) true
        (info false 0x00000073 (ECALL tt)) Ha Mode St V D4 W4) as La.
      rewrite Vc, Pc in La. rewrite Pc in Ex.
      pose proof (Turned 0x00000073 (ECALL tt) _ []
        (call_saves (value b s0 (holds w InCause)) (Z_to_bv 64 (b + 4100)) ++ vectored b) 3%nat 38%nat
        ecall_encodes ltac:(rewrite I; exact M4) Ex Logic.I La) as K.
      unfold turn_of. cbv zeta. rewrite I in K |- *. destruct (Bool.eqb (pends w) (expired w)); exact K.
    + made Step I H ltac:(exact own_address_encodes) M8 ltac:(apply performs_serves, does_own_address; exact Pc).
    + made Step I H ltac:(exact stay_encodes) M12
        ltac:(rewrite <- (Z.add_0_r (b + 4108)); apply performs_serves, does_jump;
          [cbn; auto | rewrite Z.add_0_r, <- I; exact R | exact Pc]).
Qed.

(* The tests that an instruction makes before it is an event. *)
Local Ltac each_deed H := repeat lazymatch type of H with
  | match aligned_place ?v with _ => _ end = _ => destruct (aligned_place v) as [o|]; [|discriminate H]
  | (if ?t then _ else _) = _ => destruct t; try discriminate H
  | match ?x with NormalCase => _ | DropCase => _ | EarlyCase => _ end = _ => destruct x
  end; injection H as <-.
Local Ltac all_fields :=
  constructor; cbn [after_event turn_writes turn_of trapped_with with_value spot low holds moved ticked pends
    retirements stepped with_moved deed_after deed_own same_slot negb destination];
  unfold sample_writes, vectored, timer_saves, call_saves, save_writes, return_writes;
  [ | | | intros []; cbn [slot_reg value] | | | | | |
    apply frame_later; [assumption | intros r J; listed J]];
  try through_writes.
Local Ltac name_values Vals := pose proof (Vals InX5) as V5; pose proof (Vals InX10) as V10;
  pose proof (Vals InX11) as V11; pose proof (Vals InScratch) as Vs; pose proof (Vals InEpc) as Ve;
  pose proof (Vals InCause) as Vc; pose proof (Vals InTval) as Vt;
  cbn [slot_reg] in *.
Lemma entry_moves b d w s0 s : Tracked b d w s0 s ->
  Tracked b d (after_event w TimerTaken) s0 (updated (turn_writes (turn_of b s0 w TimerTaken)) s).
Proof. intros [Pc Mode St Vals De Ti Cy Pe Co Re]. name_values Vals. all_fields. Qed.
Lemma view_moves b c d w s0 s e : Tracked b d w s0 s -> happens c w = Some e ->
  Tracked b d (after_event w e) s0 (updated (turn_writes (turn_of b s0 w e)) s).
Proof.
  intros T H. unfold happens in H.
  destruct (Bool.eqb (low w) (4096 <=? spot w)) eqn:Side; [|discriminate].
  apply Bool.eqb_prop in Side.
  destruct (low w && expired w) eqn:Free.
  - injection H as <-. exact (entry_moves _ _ _ _ _ T).
  - destruct T as [Pc Mode St Vals De Ti Cy Pe Co Re]. name_values Vals. pose proof (spots c w e H) as I.
    unfold instruction_at in H. at_each_spot I Side H; rewrite Side in *; cbn [negb destination] in *.
    all: each_deed H; all_fields.
Qed.
Lemma event_clock c w e : happens c w = Some e -> ticked (after_event w e) = ticked w.
Proof.
  unfold happens. destruct (Bool.eqb (low w) (4096 <=? spot w)) eqn:Side; [|discriminate].
  destruct (low w && expired w); [intro H; injection H as <-; reflexivity |].
  intro H. pose proof (spots c w e H) as I. unfold instruction_at in H. at_each_spot I Side H.
  all: each_deed H; reflexivity.
Qed.

Print Assumptions tracked_ground.
Print Assumptions due_tracked.
Print Assumptions frame_later.
Print Assumptions tracked_turns.
Print Assumptions retires_tracked.
Print Assumptions aligned_value.
Print Assumptions spots.
Print Assumptions one_call.
Print Assumptions entry_moves.
Print Assumptions view_moves.
Print Assumptions event_clock.
