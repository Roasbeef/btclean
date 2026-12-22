import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteInputs

/-!
  # The first RV64 FindAndDelete loop state

  Keep the next byte to copy separate from the next token boundary.
  The difference is the part of the old script awaiting transfer.

  Checked claims:
  * The real caller reaches the first iteration with both cursors at zero.
  * The result is empty, both inputs still hold and the guard is saved.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- The original inline locking object at a byte offset. -/
def lockAt (i : Nat) : Word := checkFrame + 56 + word i

/-- The scan builds a second inline script at this byte offset. -/
def resultAt (i : Nat) : Word := deleteFrame + 72 + word i

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The copy loop starts with the source range from `idx` up to
`cursor`, the bytes already retained and the number of deletions. -/
structure DeleteLoop (hash signature kept : List UInt8) (data : Word) (r : Nat → Word)
    (idx cursor removed : Nat) (s : State) : Prop where
  /-- Control is at the inline copy loop. -/
  pc : s.pc = coreRV64FindAndDeleteBase + 114
  /-- The original program and the encoded signature are still available. -/
  inputs : DeleteInputs hash signature data s.mem
  /-- The link, guard and callee saves are intact. -/
  saved : DeleteSaved r s.mem
  /-- The working registers describe the uncopied range and current result. -/
  regs : DeleteRegs r s.regs (lockAt idx) kept.length removed
  /-- Memory holds the second cursor and the precise temporary size. -/
  locals : DeleteLocals s.mem (lockAt cursor) kept.length
  /-- The temporary object holds the exact bytes retained so far. -/
  result : Core.ScriptRange s.mem (resultAt 0) (resultAt kept.length) kept

omit supplied in
/-- The two frames used by the deletion scan start below both input
objects. The initial writes use only the upper 224 bytes. -/
theorem deleteStartFrame (m : Memory) (r : Nat → Word) :
    Framed m (deleteInit (deleteSave m r)) deleteScratch 336 := by
  intro a k gap
  rw [deleteInit_frame _ _ _ (gap.storeField 112 104 (by decide)),
    deleteSave_frame _ _ _ _ (gap.storeField 112 224 (by decide))]

/-- Once the helper calls the deletion routine, both representations
enter the same empty-result state before the first comparison. -/
theorem AtDelete.begin {bits : Word} (call : AtDelete array out z bits)
    (inputs : DeleteInputs hash signature data z.mem)
    (size : hash.length = 20) :
    ∃ s, CheckedTrace permissions z s ∧ Framed z.mem s.mem deleteScratch 336 ∧
      DeleteLoop hash signature [] data z.regs 0 0 0 s := by
  have code := inputs.image.mapped size (imageIndex coreRV64FindAndDeleteBase)
    rfl (by decide +kernel)
  have ex := executable .findAndDelete (by decide +kernel)
  have cell : readLE z.mem 0xd04a98 8 = 0x6028 := inputs.image.field size rfl (by decide)
  obtain ⟨pos, limit, count, _⟩ := inputs.size
  obtain ⟨v, start, next, saved, width, mem⟩ :=
    saveDelete code ex call.live.1 call.args.1 call.args.2 count limit cell inputs.guard
  rw [← call.pc] at start
  obtain ⟨w, shift, pc, live, same⟩ :=
    deleteNonempty (start.mapped code ex.2) ex saved width pos limit
  rw [← next] at shift
  have path : CheckedTrace permissions z w := start.trans shift
  have len : readLE w.mem (checkFrame + 84) 4 = 25 := by
    rw [same, mem, deleteSave_frame _ _ _ _ (away (by decide)), inputs.length]
  obtain ⟨s, run, header, regs, init⟩ := beginDelete (path.mapped code ex.2) ex live len
  rw [← pc] at run
  rw [same, mem] at init
  have frame : Framed z.mem s.mem deleteScratch 336 := init.symm ▸ deleteStartFrame _ _
  refine ⟨s, path.trans run, frame, header, inputs.after frame, ?_, regs, ?_, ?_⟩
  · rw [init]
    exact (deleteSave_words _ _).after (deleteInit_frame _)
  · rw [init]
    exact deleteInit_locals _
  exact ⟨rfl, by decide, fun _ hi => by cases hi⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
