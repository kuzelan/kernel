-- Checked after the unchanged K0.4 Image.lean and Main.lean.
namespace K06
open K04

def unpack (size : Nat) (words : List Nat) : File :=
  ⟨size, fun n => Fin.ofNat 256 (words.getD (n / 128) 0 / 256^(n % 128))⟩

-- INPUTS

def B := 0x80000000
def T := B + 4
def U := 0x80001000

def layout (b pc : Nat) : Image :=
  ⟨b, [⟨5, 4096, b, 8, 8, 4096⟩, ⟨5, 8192, pc, 8, 4096, 4096⟩]⟩

def machine : List Nat := [0x73, 0x00, 0x20, 0x30, 0x73, 0x90, 0x02, 0x34]
def addi : List Nat := [0x93, 0x02, 0xa0, 0x02]
def ecall : List Nat := [0x73, 0x00, 0x00, 0x00]
def illegal : List Nat := [0x73, 0x10, 0x00, 0xc0]
-- The word at U+4 as the linked file has it. It selects the case.
def word : List Nat := (List.range 4).map fun d => (linked.byte (8196 + d)).val

def expected (b pc : Nat) (user : List Nat) (a : Nat) : Option Cell :=
  if b ≤ a ∧ a < b + 8 then
    some ⟨machine.getD (a-b) 0, 5, some (4096 + (a-b))⟩
  else if pc ≤ a ∧ a < pc + 8 then
    some ⟨user.getD (a-pc) 0, 5, some (8192 + (a-pc))⟩
  else if pc + 8 ≤ a ∧ a < pc + 4096 then
    some ⟨0, 5, none⟩
  else none

theorem bounds :
    0x80000000 ≤ B ∧ B % 4096 = 0 ∧ T % 4 = 0 ∧ T + 4 = B + 8 ∧
    U = B + 4096 ∧ B + 8 < U ∧ U % 4096 = 0 ∧ U + 8 < U + 4096 ∧
    U + 4096 ≤ 0x87e00000 ∧ 0x87e00000 < 2^56 ∧ 2^56 < 2^64 := by decide +kernel

-- The finite checks cover only file-backed bytes. Derive the entire
-- unbounded lookup, including fill and absence, without enumerating RAM.
def payload (f : File) (off n : Nat) (values : List Nat) : Bool :=
  (List.range n).all fun d => (f.byte (off + d)).val == values.getD d 0

theorem lookup_layout (b pc : Nat) (user : List Nat) (f : File)
    (shape : extract f = some (layout b pc))
    (m : payload f 4096 8 machine = true) (u : payload f 8192 8 user = true)
    (a : Nat) : (extract f).bind (fun i => lookup f i a) = expected b pc user a := by
  have size : 8192 + 8 ≤ f.size := by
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
  · by_cases file : a < pc + 8
    · have d : a-pc < 8 := by omega
      have p : 8192 + (a-pc) < f.size := by omega
      simp [expected, hm, hu, file, readCell, d, p, u _ d]
    · have d : ¬ a-pc < 8 := by omega
      simp [expected, hm, hu, file, Nat.le_of_not_gt file, readCell, d]
  · have noFile : ¬ (pc ≤ a ∧ a < pc + 8) :=
      fun h => hu ⟨h.1, Nat.lt_trans h.2 (Nat.add_lt_add_left (by decide) pc)⟩
    have noFill : ¬ (pc + 8 ≤ a ∧ a < pc + 4096) :=
      fun h => hu ⟨Nat.le_trans (Nat.le_add_right pc 8) h.1, h.2⟩
    simp [expected, hm, hu, noFile, noFill]

theorem linked_exact :
    extract linked = some (layout B U) ∧ Valid linked ∧ (word = ecall ∨ word = illegal) ∧
    ∀ a, (extract linked).bind (fun i => lookup linked i a) = expected B U (addi ++ word) a := by
  have shape : extract linked = some (layout B U) := by decide +kernel
  exact ⟨shape, (image_exact linked (layout B U) shape).1, by decide +kernel,
    lookup_layout B U (addi ++ word) linked shape (by decide +kernel) (by decide +kernel)⟩

#print axioms bounds
#print axioms lookup_layout
#print axioms linked_exact

-- Diagnostic renderings only. The proof above uses neither evaluator.
#eval IO.println ("transcription " ++ toString
  ((List.range linked.size).map fun p => (linked.byte p).val))
#eval IO.println ("probe " ++ report linked ((List.range 8194).map (B-1 + ·)))

end K06
