-- K0.1, U-mode memory authority after release (contract v0.5.1).
namespace K01

inductive Role where
  | A | B | S
  deriving DecidableEq, Repr

inductive Op where
  | Read | Write | Execute
  deriving DecidableEq, Repr

inductive Object where
  | Code (owner : Role)
  | Data (owner : Role)
  | Store | Grants | Kernel | Devices
  deriving DecidableEq, Repr

open Role Op Object

-- Reviewed permissions, transcribed independently of the decision rules.
def policy : List (Role × Op × Object) := [
  (A, Read, Code A), (A, Execute, Code A),
  (A, Read, Data A), (A, Write,   Data A),
  (B, Read, Code B), (B, Execute, Code B),
  (B, Read, Data B), (B, Write,   Data B),
  (S, Read, Code S), (S, Execute, Code S),
  (S, Read, Data S), (S, Write,   Data S),
  (S, Read, Store),  (S, Read,    Grants)
]

def allowed (r : Role) (op : Op) (o : Object) : Bool :=
  match r, op, o with
  | _, Read, Code owner | _, Execute, Code owner => decide (r = owner)
  | _, Read, Data owner | _, Write, Data owner => decide (r = owner)
  | S, Read, Store | S, Read, Grants => true
  | _, _, _ => false

-- Keep Lean's logical List.Mem, but decide it directly to avoid the
-- standard instance's dependency on propositional extensionality.
local instance queryMem (q : Role × Op × Object) :
    (xs : List (Role × Op × Object)) → Decidable (q ∈ xs)
  | [] => isFalse (fun h => nomatch h)
  | x :: xs =>
    if eq : q = x then isTrue (eq ▸ List.Mem.head xs)
    else match queryMem q xs with
      | isTrue h => isTrue (.tail x h)
      | isFalse h => isFalse (by
          intro member
          cases member with
          | head => exact eq rfl
          | tail _ rest => exact h rest)

-- Observe the four positive witnesses and the three control inputs before checking.
#eval do
  for (r, op, o) in [(A, Write, Data A), (B, Write, Data B), (S, Read, Store),
                     (S, Read, Grants), (A, Write, Store), (A, Read, Data B),
                     (A, Execute, Data A)] do
    IO.println s!"{repr (r, op, o)} allowed={allowed r op o} policy={decide ((r, op, o) ∈ policy)}"

theorem authority_exact (r : Role) (op : Op) (o : Object) :
    allowed r op o = true ↔ (r, op, o) ∈ policy := by
  cases r <;> cases op <;> cases o <;> try cases ‹Role›
  all_goals decide

theorem write_confined (r : Role) (o : Object) :
    allowed r Write o = true → o = Data r := by
  have h : (r, Write, o) ∈ policy → o = Data r := by
    cases r <;> cases o <;> try cases ‹Role›
    all_goals decide
  exact fun grant => h ((authority_exact r Write o).mp grant)

theorem peer_denied (r owner : Role) (op : Op) (other : r ≠ owner) :
    allowed r op (Code owner) = false ∧ allowed r op (Data owner) = false := by
  have h : r ≠ owner → (r, op, Code owner) ∉ policy ∧ (r, op, Data owner) ∉ policy := by
    cases r <;> cases owner <;> cases op <;> decide
  exact ⟨Bool.eq_false_iff.mpr (fun grant => (h other).1 ((authority_exact ..).mp grant)),
         Bool.eq_false_iff.mpr (fun grant => (h other).2 ((authority_exact ..).mp grant))⟩

theorem kernel_devices_denied (r : Role) (op : Op) :
    allowed r op Kernel = false ∧ allowed r op Devices = false := by
  have h : (r, op, Kernel) ∉ policy ∧ (r, op, Devices) ∉ policy := by
    cases r <;> cases op <;> decide
  exact ⟨Bool.eq_false_iff.mpr (fun grant => h.1 ((authority_exact ..).mp grant)),
         Bool.eq_false_iff.mpr (fun grant => h.2 ((authority_exact ..).mp grant))⟩

theorem a_write_data : allowed A Write (Data A) = true :=
  (authority_exact A Write (Data A)).mpr (by decide)

theorem b_write_data : allowed B Write (Data B) = true :=
  (authority_exact B Write (Data B)).mpr (by decide)

theorem s_read_store : allowed S Read Store = true :=
  (authority_exact S Read Store).mpr (by decide)

theorem s_read_grants : allowed S Read Grants = true :=
  (authority_exact S Read Grants).mpr (by decide)

theorem a_read_b_denied : allowed A Read (Data B) = false :=
  (peer_denied A B Read (by decide)).2

#print axioms authority_exact
#print axioms write_confined
#print axioms peer_denied
#print axioms kernel_devices_denied
#print axioms a_write_data
#print axioms b_write_data
#print axioms s_read_store
#print axioms s_read_grants
#print axioms a_read_b_denied

end K01
