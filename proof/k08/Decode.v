(* K0.8. Read a call from ten recorded states. Nothing here sees the program,
   its base or what the model predicts. *)
From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* One state is 66 unsigned words: PC, privilege, x0 to x31, mstatus, mcause,
   mepc, mtval, mscratch, minstret, mtvec, mie, mip, misa, mhartid, menvcfg,
   mcounteren, mcountinhibit, pmpcfg0, pmpcfg2, pmpaddr0 to pmpaddr15. *)
Definition field_count := 66%nat.
Definition f_pc := 0%nat.
Definition f_privilege := 1%nat.
Definition f_x i := (2 + i)%nat.
Definition f_mcause := 35%nat.
Definition f_mepc := 36%nat.
Definition f_mtvec := 40%nat.

Inductive Check := Privileges | PreTrapPC | TrapEntryPC | Cause | ResumedPC | CallerRegister | NextPC.
Inductive Verdict :=
| OneCall (site result resumed : Z)
| Mismatch (check : Check) (expected observed : Z)
| Malformed.

(* State k is the one after k calls. The ECALL is the third. *)
Definition recorded (trace : list (list Z)) k i := nth i (nth k trace []) 0.
Definition next_word a := (a + 4) mod 18446744073709551616.
Definition call_checks trace : list (Check * Z * Z) :=
  let at_ := recorded trace in
  map (fun '(k, p) => (Privileges, p, at_ k f_privilege))
    (combine (seq 0 10) [3; 0; 0; 3; 3; 3; 3; 3; 0; 0]) ++
  [(PreTrapPC, at_ 3%nat f_mepc, at_ 2%nat f_pc);
   (TrapEntryPC, at_ 2%nat f_mtvec, at_ 3%nat f_pc);
   (Cause, 8, at_ 3%nat f_mcause);
   (ResumedPC, next_word (at_ 3%nat f_mepc), at_ 8%nat f_pc)] ++
  map (fun i => (CallerRegister, at_ 2%nat (f_x i), at_ 8%nat (f_x i))) (seq 0 10 ++ seq 11 21) ++
  [(NextPC, next_word (at_ 8%nat f_pc), at_ 9%nat f_pc)].
Definition well_formed (trace : list (list Z)) :=
  andb (length trace =? 10)%nat (forallb (fun row => length row =? field_count)%nat trace).
Definition decode trace : Verdict :=
  if well_formed trace then
    match find (fun '(_, expected, observed) => negb (expected =? observed)) (call_checks trace) with
    | Some (check, expected, observed) => Mismatch check expected observed
    | None => OneCall (recorded trace 2 f_pc) (recorded trace 8 (f_x 10)) (recorded trace 8 f_pc)
    end
  else Malformed.

(* Where two traces first differ: state, field and both values. A missing
   state or field differs as None. *)
Fixpoint first_field i (row other : list Z) : option (nat * option Z * option Z) :=
  match row, other with
  | [], [] => None
  | v :: row', w :: other' => if v =? w then first_field (S i) row' other' else Some (i, Some v, Some w)
  | _, _ => Some (i, hd_error row, hd_error other)
  end.
Fixpoint first_difference k (trace other : list (list Z)) : option (nat * nat * option Z * option Z) :=
  match trace, other with
  | [], [] => None
  | row :: trace', row' :: other' =>
      match first_field 0 row row' with
      | None => first_difference (S k) trace' other'
      | Some (i, v, w) => Some (k, i, v, w)
      end
  | _, _ => Some (k, 0%nat, None, None)
  end.
