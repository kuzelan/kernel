(* K1.12. An arbitrary list of switches. A wrong number or an injected exception ends the history. *)
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Base ConcurrencyInterfaceTypesV2.
From Riscv Require Import rv64d_types rv64d.
From K11 Require Import Shared.
From K1 Require Import Masked Unlocked SwitchRole CommitSteps MachineException Containment CommitStart Commit.
Import ListNotations.
Local Open Scope Z_scope.

Definition commit_request := (bv 64 * option (nat * ExceptionContext))%type.
Definition commit_boundary (q : commit_request) :=
  match q with (x, Some (n,_)) => (4 <= n <= commit_count x)%nat | _ => True end.
Fixpoint commit_history L prev (qs : list commit_request) : Prop :=
  match qs with
  | [] => True
  | (x,inj) :: rest => forall mem clock i s b ra,
    commit_pmp prev s -> commit_entry L mem s b ra x -> (forall j, clocked (clock j)) ->
    let k := match inj with Some (n,_) => n | None => commit_count x end in
    commit_until L mem clock i s b x k /\
    exists u, commit_after mem clock i s k = Some u /\
      match inj, commit_role x with
      | None, Some r => Masked u ra /\ commit_window_ok L r x u /\ commit_history L u rest
      | None, None => Contained mem u b /\ commit_pmp s u /\ register_lookup mscratch u = Z_to_bv 64 0 /\
                      commit_stays mem u b
      | Some (_,e), _ => exists t, commit_inject mem u e = Some t /\ Masked t (b + 84) /\
                          commit_kept u t /\ Contained mem t b /\ commit_stays mem t b
      end
  end.
Theorem commit_histories : forall f L prev qs, Fits f L -> unlocked prev ->
  Forall commit_boundary qs -> commit_history L prev qs.
Proof.
  intros f L prev qs Fit. revert prev.
  induction qs as [|[x inj] rest IH]; intros prev U Good; [exact I|].
  inversion Good as [|? ? Boundary More]; subst. cbn [commit_history].
  intros mem clock i s b ra [Same _] Entry C.
  (* Only the configuration vector is needed to carry the absence of locks to the next entry. *)
  assert (Free : unlocked s) by (unfold unlocked, slot_byte; rewrite Same; exact U).
  destruct (commit_switch f L mem clock i s b ra x Fit Entry Free C) as [Prefix [u [Run Result]]].
  destruct inj as [[k e]|].
  - (* The last boundary can be the caller's return address. *)
    change (4 <= k <= commit_count x)%nat in Boundary. split; [intros n N; apply Prefix; lia|].
    destruct (Prefix k (proj2 Boundary)) as (v & Y & _ & [a [M _]] & V & _).
    rewrite (proj2 (Nat.ltb_ge _ _) (proj1 Boundary)) in V.
    exists v. split; [exact Y|].
    destruct (contained_exception mem v b a e (commit_guard_at _ _ _ (proj1 Entry) V) M)
      as (t & X & T & A & K).
    exists t. exact (conj X (conj A (conj K (conj T (contained_stays _ _ _ T))))).
  - split; [exact Prefix|]. exists u. split; [exact Run|]. destruct (commit_role x) as [r|].
    + destruct Result as [M Ok]. split; [exact M|]. split; [exact Ok|].
      destruct Ok as (_ & _ & Read & _). exact (IH u (accepted_unlocked u _ Read) More).
    + destruct Result as (T & _ & P & Z). exact (conj T (conj P (conj Z (contained_stays _ _ _ T)))).
Qed.

Print Assumptions commit_histories.
