-- Concatenated after Image.lean by tools/k04.py. JSON for observation only.
namespace K04

private def arrayText (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

private def segmentText (s : Segment) : String :=
  arrayText ([s.flags, s.offset, s.addr, s.filesz, s.memsz, s.align].map toString)

private def cellText (f : File) (i : Image) (a : Nat) : String :=
  match lookup f i a with
  | none => arrayText [toString a]
  | some c =>
    arrayText [toString a, toString c.value, toString c.flags,
      (c.source.map toString).getD "null"]

def report (f : File) (addresses : List Nat) : String :=
  match extract f with
  | none => "null"
  | some i => arrayText [toString i.entry, arrayText (i.segments.map segmentText),
                          arrayText (addresses.map (cellText f i))]

end K04

-- Read at most the profile cap plus one byte. Fail on a short read or size change.
def main (args : List String) : IO Unit := do
  let path :: queries := args | throw (IO.userError "missing file")
  let some addresses := queries.mapM String.toNat? | throw (IO.userError "invalid address")
  let path : System.FilePath := path
  let size := (← path.metadata).byteSize.toNat
  if size > 2^27 then
    IO.println "null"
    return
  let h ← IO.FS.Handle.mk path .read
  let data ← h.read (size + 1).toUSize
  unless data.size = size do throw (IO.userError "incomplete or changed file")
  let f : K04.File := ⟨data.size, fun n => Fin.ofNat 256 (data[n]?.getD 0).toNat⟩
  IO.println (K04.report f addresses)
