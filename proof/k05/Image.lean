-- Checked after the unchanged K0.4 Image.lean and Main.lean.
namespace K05
open K04

def unpack (size : Nat) (words : List Nat) : File :=
  ⟨size, fun n => Fin.ofNat 256 (words.getD (n / 128) 0 / 256^(n % 128))⟩

-- INPUTS

def B := 0x80000000
def T := B + 4
def U := 0x80001000

def layout (b pc : Nat) : Image :=
  ⟨b, [⟨5, 4096, b, 8, 8, 4096⟩, ⟨5, 8192, pc, 4, 4096, 4096⟩]⟩

def machine : List Nat := [0x73, 0x00, 0x20, 0x30, 0x13, 0x00, 0x00, 0x00]
def user : List Nat := [0x93, 0x02, 0xa0, 0x02]

def expected (b pc a : Nat) : Option Cell :=
  if b ≤ a ∧ a < b + 8 then
    some ⟨machine.getD (a-b) 0, 5, some (4096 + (a-b))⟩
  else if pc ≤ a ∧ a < pc + 4 then
    some ⟨user.getD (a-pc) 0, 5, some (8192 + (a-pc))⟩
  else if pc + 4 ≤ a ∧ a < pc + 4096 then
    some ⟨0, 5, none⟩
  else none

theorem bounds :
    0x80000000 ≤ B ∧ B % 4096 = 0 ∧ T % 4 = 0 ∧ T + 4 = B + 8 ∧
    U = B + 4096 ∧ B + 8 < U ∧ U % 4096 = 0 ∧ U + 4 < U + 4096 ∧
    U + 4096 ≤ 0x87e00000 ∧ 0x87e00000 < 2^56 ∧ 2^56 < 2^64 := by decide +kernel

-- The finite checks cover only file-backed bytes. Derive the entire
-- unbounded lookup, including fill and absence, without enumerating RAM.
def payload (f : File) (off n : Nat) (values : List Nat) : Bool :=
  (List.range n).all fun d => (f.byte (off + d)).val == values.getD d 0

theorem lookup_layout (b pc : Nat) (f : File) (shape : extract f = some (layout b pc))
    (m : payload f 4096 8 machine = true) (u : payload f 8192 4 user = true)
    (a : Nat) : (extract f).bind (fun i => lookup f i a) = expected b pc a := by
  have size : 8192 + 4 ≤ f.size := by
    have h := image_exact f (layout b pc) shape
    have count : 1 < K04.count f := by rw [← h.2.2.1]; exact Nat.lt_succ_self 1
    have bound := source_bound h.1 count
    rw [← Option.some.inj (h.2.2.2.1 1 count)] at bound
    exact bound
  simp only [payload, List.all_eq_true, List.mem_range, beq_iff_eq] at m u
  rw [shape, Option.bind_some]
  simp only [lookup, layout, List.find?_cons, List.find?_nil, contains]
  by_cases hm : b ≤ a ∧ a < b + 8
  · have d : a-b < 8 := by omega
    have p : 4096 + (a-b) < f.size := by omega
    simp [expected, hm, readCell, d, p, m _ d]
  by_cases hu : pc ≤ a ∧ a < pc + 4096
  · by_cases file : a < pc + 4
    · have d : a-pc < 4 := by omega
      have p : 8192 + (a-pc) < f.size := by omega
      simp [expected, hm, hu, file, readCell, d, p, u _ d]
    · have d : ¬ a-pc < 4 := by omega
      simp [expected, hm, hu, file, Nat.le_of_not_gt file, readCell, d]
  · have noFile : ¬ (pc ≤ a ∧ a < pc + 4) :=
      fun h => hu ⟨h.1, Nat.lt_trans h.2 (Nat.add_lt_add_left (by decide) pc)⟩
    have noFill : ¬ (pc + 4 ≤ a ∧ a < pc + 4096) :=
      fun h => hu ⟨Nat.le_trans (Nat.le_add_right pc 4) h.1, h.2⟩
    simp [expected, hm, hu, noFile, noFill]

theorem linked_exact :
    extract linked = some (layout B U) ∧ Valid linked ∧
    ∀ a, (extract linked).bind (fun i => lookup linked i a) = expected B U a := by
  have shape : extract linked = some (layout B U) := by decide +kernel
  exact ⟨shape, (image_exact linked (layout B U) shape).1,
    lookup_layout B U linked shape (by decide +kernel) (by decide +kernel)⟩

#print axioms bounds
#print axioms lookup_layout
#print axioms linked_exact

-- Diagnostic renderings only. The proof above uses neither evaluator.
#eval IO.println ("transcription " ++ toString
  ((List.range linked.size).map fun p => (linked.byte p).val))
#eval IO.println ("probe " ++ report linked ((List.range 8194).map (B-1 + ·)))

end K05
