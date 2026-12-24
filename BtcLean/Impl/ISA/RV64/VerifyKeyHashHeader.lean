import BtcLean.Impl.ISA.RV64.VerifyKeyHashInlineHeader

/-!
  # Signature header continuations on RV64

  The header length determines whether the linked builder needs a second
  call. The second source is either one stack byte or a pair of registers.

  Checked claims:
  * A direct push is ready after the marker insertion and still owns its inputs.
  * The thread guard and its cell survive the insertion.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig script hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [room : StackRoom (BitVec 64)]

/-- A direct push resumes at the first payload block. PUSHDATA1 has a
separate payload block. PUSHDATA2 jumps back to the direct one. -/
def headerLink (n : Nat) : Word :=
  coreRV64BuildSignatureScriptBase + byWidth n 82 288 82

/-- A direct header is ready immediately. PUSHDATA1 requires the second
insertion. PUSHDATA2 shifts the empty suffix by two before its stores. -/
def HeaderSteps (n : Nat) (y u : State) : Prop :=
  byWidth n (u = y)
    (∃ v, CheckedTrace permissions y v ∧ Inserted 1 v u)
    (∃ back, ZeroMove (coreRV64BuildSignatureScriptBase + 440) builderFrame
      (pushObject + 1) (pushObject + 3) y back ∧ CheckedTrace permissions back u)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The complete header and the remaining builder state at the start
of the payload path. -/
structure AtHeader (script signature : List UInt8) (array : Word) (b y u : State) : Prop where
  /-- The first insertion is followed by the calls appropriate to the length. -/
  path : HeaderSteps signature.length y u
  /-- The next instruction is the corresponding payload block. -/
  pc : u.pc = headerLink signature.length
  /-- The entire inline header agrees with the independent push encoding. -/
  inlineBytes : InlineHeader u.mem (Spend.signatureHeader signature)
  /-- The original signature, object address and guard pointer are available. -/
  regs : BuildLive b.regs array u.regs
  /-- The builder retains all registers and its guard saved on entry. -/
  saved : BuilderSaved b.regs u.mem
  /-- The frame and the inline object delimit the writes since builder entry. -/
  reads : BuilderReads b.mem u.mem
  /-- The static interpreter image has not changed. -/
  image : ScriptImage script u.mem

/-- In the direct case the first insertion finished the entire header.
No second call is needed. -/
theorem AtMarker.short (h : AtMarker script signature key ptr address array b z y)
    (le : signature.length ≤ 75) : AtHeader script signature array b y y := by
  have bound : signature.length ≤ 520 := by omega
  have form := Spend.signatureHeader_eq bound
  rw [ite_eq_left le] at form
  refine ⟨?_, ?_, ?_, h.regs, h.saved, h.reads, h.image⟩
  · rw [HeaderSteps, byWidth, ite_eq_left le]
  · rw [h.pc, headerLink, markerLink, byWidth, byWidth, ite_eq_left le, ite_eq_left le]
  rw [form]
  exact inlineOne h.count (h.first bound form)

omit supplied room in
/-- The earlier insertion left both guard reads intact. -/
theorem AtInsert.guard (h : AtInsert signature array b z) (first : Inserted 0 z y) :
    readLE y.mem 0xd04a98 8 = 0x6028 ∧ readLE y.mem 0x6028 8 = 0xc0ffee :=
  ⟨(first.same (away (by decide)) (away (by decide))).trans h.guards.1,
    (first.same (away (by decide)) (away (by decide))).trans h.guards.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
