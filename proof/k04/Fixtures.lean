-- Fixed tests over the actual ELF files. Only the input block is generated.
namespace K04.Fixtures

def unpack (size : Nat) (words : List Nat) : File :=
  ⟨size, fun n => Fin.ofNat 256 (words.getD (n / 128) 0 / 256^(n % 128))⟩

-- INPUTS

def B := 0x80000000
def D := 0x80002000
def T := 0x80003000

-- Raw edits use byte indices into the linked files. Never
-- construct a modified Image or supply the extractor with decoded fields.
def patch (p width value : Nat) (f : File := multi) : File :=
  ⟨f.size, fun n => if p ≤ n ∧ n < p + width then
      Fin.ofNat 256 (value / 256^(n-p))
    else f.byte n⟩

def adjacent := patch 104 8 8192
def overlap := patch 104 8 8193
def short := patch 160 8 15
def duplicate : File :=
  ⟨multi.size, fun n => multi.byte (if 120 ≤ n ∧ n < 176 then n-56 else n)⟩
def farOffset := patch 128 8 (2^64 - 4096)
def wrapEnd := patch 160 8 4096 (patch 152 8 4096 farOffset)

def atAddress (f : File) (a : Nat) : Option Cell :=
  (extract f).bind (fun i => lookup f i a)

def cells (f : File) (addr count : Nat) : List (Option Cell) :=
  (List.range count).map (fun d => atAddress f (addr + d))

def rx : Segment := ⟨5, 4096, B, 4, 4, 4096⟩
def rw (addr size : Nat) : Segment := ⟨6, 8192, addr, 4, size, 4096⟩

def code : List (Option Cell) :=
  [some ⟨0x93, 5, some 4096⟩, some ⟨0x02, 5, some 4097⟩,
   some ⟨0xa0, 5, some 4098⟩, some ⟨0x02, 5, some 4099⟩]

def payload : List (Option Cell) :=
  [some ⟨0x11, 6, some 8192⟩, some ⟨0x00, 6, some 8193⟩,
   some ⟨0xa5, 6, some 8194⟩, some ⟨0xff, 6, some 8195⟩]

def contents := payload ++ List.replicate 12 (some (Cell.mk 0 6 none))

theorem first_exact :
    extract first = some ⟨B, [rx]⟩ ∧ cells first B 5 = code ++ [none] := by decide +kernel

theorem multi_exact :
    extract multi = some ⟨B, [rx, rw D 16]⟩ ∧
    cells multi B 5 = code ++ [none] ∧
    cells multi (D-1) 18 = [none] ++ contents ++ [none] := by decide +kernel

theorem adjacent_exact :
    extract adjacent = some ⟨B, [⟨5, 4096, B, 4, 8192, 4096⟩, rw D 16]⟩ ∧
    cells adjacent B 5 = code ++ [some ⟨0, 5, none⟩] ∧
    cells adjacent (D-1) 18 = [some ⟨0, 5, none⟩] ++ contents ++ [none] := by decide +kernel

theorem short_exact :
    extract short = some ⟨B, [rx, rw D 15]⟩ ∧
    cells short D 16 = payload ++ List.replicate 11 (some ⟨0, 6, none⟩) ++ [none] := by
  decide +kernel

theorem fill_overlap : extract overlap = none := by decide +kernel
theorem duplicate_load : extract duplicate = none := by decide +kernel
theorem far_offset : extract farOffset = none := by decide +kernel
theorem data_entry : extract (patch 24 8 D) = none := by decide +kernel
theorem partial_entry : extract (patch 96 8 3) = none := by decide +kernel
theorem writable_code : extract (patch 124 4 7) = none := by decide +kernel
theorem wrap_end : extract wrapEnd = none := by decide +kernel
theorem short_header : extract { multi with size := 63 } = none := by decide +kernel
theorem short_table : extract { multi with size := 175 } = none := by decide +kernel

-- Put the payload in the header. Only the table needs byte 119.
def tableEnd : File := { (patch 72 8 0 first) with size := 120 }

theorem table_end_exact :
    extract tableEnd = some ⟨B, [⟨5, 0, B, 4, 4, 4096⟩]⟩ ∧
    cells tableEnd B 5 =
      [some ⟨0x7f, 5, some 0⟩, some ⟨0x45, 5, some 1⟩,
       some ⟨0x4c, 5, some 2⟩, some ⟨0x46, 5, some 3⟩, none] := by decide +kernel

theorem table_one_short :
    let f := { tableEnd with size := 119 }
    checkTable f = true ∧ extract f = none := by decide +kernel

theorem subject_exact :
    extract subject = some ⟨B, [rx, rw (if shifted then T else D) 16]⟩ ∧
    cells subject B 5 = code ++ [none] ∧
    cells subject (D-1) 18 = (if shifted then List.replicate 18 none
                             else [none] ++ contents ++ [none]) ∧
    cells subject (T-1) 18 = (if shifted then [none] ++ contents ++ [none]
                             else List.replicate 18 none) := by decide +kernel

#print axioms first_exact
#print axioms multi_exact
#print axioms adjacent_exact
#print axioms short_exact
#print axioms fill_overlap
#print axioms duplicate_load
#print axioms far_offset
#print axioms data_entry
#print axioms partial_entry
#print axioms writable_code
#print axioms wrap_end
#print axioms short_header
#print axioms short_table
#print axioms table_end_exact
#print axioms table_one_short
#print axioms subject_exact

-- Independently render every byte seen by Lean, including unused padding.
def transcription (f : File) : String := Id.run do
  let hexDigit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 87+n)
  let mut result := ""
  for p in [:f.size] do
    let v := (f.byte p).val
    result := (result.push (hexDigit (v/16))).push (hexDigit (v%16))
  return result

#eval IO.println ("transcription first " ++ transcription first)
#eval IO.println ("transcription multi " ++ transcription multi)
#eval IO.println ("transcription subject " ++ transcription subject)

def probes := (List.range 5).map (B + ·) ++ (List.range 18).map (D-1 + ·) ++
              (List.range 18).map (T-1 + ·)

#eval IO.println ("probe first " ++ report first probes)
#eval IO.println ("probe multi " ++ report multi probes)
#eval IO.println ("probe subject " ++ report subject probes)
#eval IO.println ("probe adjacent " ++ report adjacent probes)
#eval IO.println ("probe short " ++ report short probes)
#eval IO.println ("probe overlap " ++ report overlap probes)

-- Check this last, unchanged on both inputs. A successful move must falsify it.
theorem original_layout : atAddress subject D = some ⟨0x11, 6, some 8192⟩ := by decide +kernel

end K04.Fixtures
