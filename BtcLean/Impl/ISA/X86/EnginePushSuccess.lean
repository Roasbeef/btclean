import BtcLean.Impl.ISA.X86.EnginePushStacks

/-!
  # The marked engine at the checked x86-64 return

  The tokenizer and transaction fields occupy separate parts of
  the engine from the P2SH marker. The marker also lies outside
  the witness-program pointer tested in the epilogue.

  Checked claims:
  * A marked engine with both stack headers installed reaches
    the linked return with a nil error and the marker still set.
  * The returned engine has a fresh tokenizer, the caller's input
    slice and index, both empty stacks and the selected script index.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt txCopy tokenizer tokenFields)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {sp fs vm pair script len cap main alt : Word} {s : State}

/-- The checked return with the completed engine marked for P2SH. -/
def HashSuccess (p : Permissions) (live : Word → Prop) (sp fs vm pair : Word)
    (m : Memory) (r : Nat → Word) (script len cap main alt : Word) (s : State) : Prop :=
  SuccessWith (mark (completed m vm pair script len cap r main alt) vm)
    p live sp fs vm pair m r script len cap main alt s

/-- The P2SH marker is one in the returned engine. -/
theorem HashSuccess.marker (h : HashSuccess p live sp fs vm pair m r script len cap main alt s) :
    readLE s.mem (vm + 82) 1 = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  rw [data.bytes.read 82 1 (by decide)]
  simp [mark, readByte, storeLE]

/-- The embedded tokenizer starts at cursor zero on the selected
script with no error and ordinal minus one. -/
theorem HashSuccess.fresh (h : HashSuccess p live sp fs vm pair m r script len cap main alt s) :
    Scan.Fresh s.mem (vm + 176) (if len = 0 then r 0 else script)
      (if len = 0 then r 3 else len) (if len = 0 then r 1 else cap) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, data.bytes.read, mark,
    DisjointRead.read_field]
  simpa only [Scan.Fresh, BitVec.add_assoc] using
    completed_fresh m vm pair script len cap r main alt

/-- The input index, pointer and count agree with the caller. -/
theorem HashSuccess.input (h : HashSuccess p live sp fs vm pair m r script len cap main alt s) :
    readLE s.mem (vm + 72) 8 = r 6 ∧ readLE s.mem (vm + 16) 8 = readLE m (r 7 + 8) 8 ∧
    readLE s.mem (vm + 24) 8 = readLE m (r 7 + 16) 8 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [data.bytes.read, mark, DisjointRead.read_field]
  exact completed_input m vm pair script len cap r main alt

/-- Both execution stacks are empty, the script array has two
entries and the starting index skips an empty unlocking script. -/
theorem HashSuccess.headers (h : HashSuccess p live sp fs vm pair m r script len cap main alt s) :
    SliceAt s.mem (vm + 128) pair 2 2 ∧
    readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) ∧
    SliceAt s.mem (vm + 288) main 0 1003 ∧ SliceAt s.mem (vm + 320) alt 0 1000 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, data⟩ := h
  simp (disch := decide) only [SliceAt, BitVec.add_assoc, data.bytes.read, mark, completed,
    txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields,
    DisjointRead.read_field]
  simpa only [SliceAt, BitVec.add_assoc] using stacksModel_headers vm pair len r main alt

/-- The linked tokenizer, transaction copy, witness test and
epilogue return the marked engine with the caller state restored. -/
theorem AtTokenizerWith.finishHash
    (h : AtTokenizerWith (mark (stacksModel vm pair len r main alt) vm)
      p live sp fs vm pair m r script len cap main alt s)
    (env : Setup p live sp m) (src : Transaction p live sp (r 7)) (stack : r 4 = sp + 200)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    Returns p s (HashSuccess p live sp fs vm pair m r script len cap main alt) := by
  have index : readLE s.mem (vm + 152) 8 = (if len = 0 then 1 else 0) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, data⟩ := h
    simp (disch := decide) only [data.bytes.read, mark, DisjointRead.read_field]
    exact (stacksModel_headers vm pair len r main alt).2.1
  obtain ⟨_, u, run, copy⟩ := h.initialize index env
  obtain ⟨_, v, stores, ready⟩ := copy.finish env src
  rw [completed_mark] at ready
  have absent : readLE (mark (completed m vm pair script len cap r main alt) vm)
      (vm + 392) 8 = 0 := by
    simp (disch := decide) only [mark, DisjointRead.read_field, completed_noWitness]
  obtain ⟨before, out, tail, ret, last, ok⟩ := ready.finish absent env stack canonical
  exact ⟨before, out, run.trans (stores.trans tail), ret, last, ok⟩

end BtcLean.Impl.ISA.X86.NewEngine
