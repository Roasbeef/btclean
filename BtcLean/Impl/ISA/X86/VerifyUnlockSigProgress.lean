import BtcLean.Impl.ISA.X86.VerifyUnlockSigTransfer

/-!
  # The three routes to signature payload setup

  The insertion returns directly to +90 for lengths up to 75.
  Otherwise the next checked transfer shifts an empty tail, either in
  a second insertion or in the builder itself.

  Checked claims:
  * The same signature bounds supply both additional length paths.
  * The caller can read the guard and the script count after the
    first return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

/-- The inline destination lies in the second local CScript. -/
def pushObject : Word := helperSP + 80

/-- The builder writes only below its saved canary and in the
output script while completing this header. -/
def HeaderReads (m after : Memory) : Prop :=
  ∀ a k, DisjointRead (insertSP - 8) 80 a k → DisjointRead pushObject 32 a k →
    readLE after a k = readLE m a k

/-- The direct case starts at the payload site. Each longer case
uses its own transfer and resumes on the same nested execution. -/
def HeaderPath (n : Nat) (first last : State) : Prop :=
  if n ≤ 75 then last = first
  else if n ≤ 255 then
    ∃ stub back mid, CheckedTrace permissions first stub ∧
      BuilderShift (insertSP - 8) (coreAMD64PrevectorInsertBase + 73)
        (pushObject + 1) (pushObject + 2) stub back ∧
      Returns permissions back (· = mid) ∧
      mid.pc = coreAMD64BuildSignatureScriptBase + 363 ∧ CheckedTrace permissions mid last
  else
    ∃ stub back, CheckedTrace permissions first stub ∧
      BuilderShift (builderSP - 8) (coreAMD64BuildSignatureScriptBase + 677)
        (pushObject + 1) (pushObject + 3) stub back ∧ CheckedTrace permissions back last

/-- The direct header has the exact canonical length and bytes. -/
def HeaderBytes (m : Memory) (signature : List UInt8) : Prop :=
  let bytes := Spend.signatureHeader signature
  readLE m (pushObject + 28) 4 = word bytes.length ∧
    Core.ScriptRange m pushObject (pushObject + word bytes.length) bytes

/-- The common payload setup has the same stack address, script,
signature vector and live-memory guarantees on each route. -/
structure BeforePayload (signature : List UInt8) (array : Word) (first last : State) : Prop where
  /-- The route follows the measured width. -/
  path : HeaderPath signature.length first last
  /-- Every arm reaches the first payload instruction. -/
  pc : last.pc = coreAMD64BuildSignatureScriptBase + 90
  /-- The thread pointer still supplies the original canary. -/
  tls : last.fsBase = 0x6000
  /-- RSP still addresses the builder frame. -/
  top : last.regs 4 = builderSP
  /-- RBX and RBP still point to the script and the signature vector. -/
  args : last.regs 3 = pushObject ∧ last.regs 5 = array
  /-- All script-external reads outside the scratch are preserved. -/
  frame : HeaderReads first.mem last.mem
  /-- The independent encoded header fills the script exactly. -/
  header : HeaderBytes last.mem signature
  /-- The direction flag stays clear. -/
  direction : last.directionFlag = false

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The retained operands give the measured signature bounds, count
one and the thread base required for both length encodings. -/
theorem SignatureMarker.bounds
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out) :
    UserSpan permissions.readable array 16 ∧
      readLE out.mem array 8 = ptr ∧
      readLE out.mem (array + 8) 8 = ptr + word signature.length ∧
      readLE out.mem (pushObject + 28) 4 = 1 ∧ out.fsBase = 0x6000 := by
  have read := h.start.start.operands.1
  rw [h.start.start.arg] at read
  have slot : Core.Output.Holds out.mem array ptr (ptr + word signature.length) signature := by
    simpa [word] using h.stack.storage.1 0 (by simp)
  exact ⟨by simpa using read.field 0 16 (by decide), slot.1.1, slot.1.2.1,
    (h.start.installed h.returned).1,
    h.returned.tls.trans (h.start.called.tls.trans h.start.start.path.tls)⟩

/-- The byte in the active script equals the independent header's head. -/
theorem SignatureMarker.first
    (h : SignatureMarker hash signature key array ptr address v u entry s t z out) :
    (Spend.signatureHeader signature).head? = some (UInt8.ofBitVec (out.mem pushObject)) := by
  obtain ⟨op, extra, view, bytes, _⟩ := h.marker
  have eq : out.mem pushObject = op.toBitVec := by
    simpa [word, pushObject] using view.contents 0 (by simp)
  rw [bytes, eq]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
