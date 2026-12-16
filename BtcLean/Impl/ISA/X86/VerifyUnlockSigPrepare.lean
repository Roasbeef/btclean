import BtcLean.Impl.ISA.X86.VerifyUnlockSigCapacity

/-!
  # The signature builder calls the measured helper

  After the same capacity test, small encodings use the existing
  inline storage and larger ones request a new allocation. Both
  paths save the actual linked return below the current frame.

  Checked claims:
  * The direct path reaches memmove with a zero byte count.
  * The larger requests carry the exact new capacity and script address.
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

/-- The builder's two capacity continuations save different return addresses. -/
def bodyLink (signature : List UInt8) : Word :=
  coreAMD64BuildSignatureScriptBase + if signature.length ≤ 27 then 150 else 494

/-- The script and source registers, actual next call, link and
memory effects at the start of the payload append. -/
structure PayloadCall (signature : List UInt8) (ptr : Word) (x stub : State) : Prop where
  /-- Checked steps from the size comparison reach this callee. -/
  trace : CheckedTrace permissions x stub
  /-- Only the new return link was written. -/
  mem : stub.mem = storeLE 8 x.mem (builderSP - 8) (bodyLink signature)
  /-- The stack pointer addresses that link. -/
  top : stub.regs 4 = builderSP - 8
  /-- The thread pointer is unchanged. -/
  tls : stub.fsBase = 0x6000
  /-- RBX retains the destination script object. -/
  object : stub.regs 3 = pushObject
  /-- The original signature bounds and byte length are live across the call. -/
  source : stub.regs 12 = ptr ∧ stub.regs 14 = word signature.length ∧
    stub.regs 15 = ptr + word signature.length
  /-- The call site and arguments depend on whether the entire push fits. -/
  request :
    let width := word (Spend.signatureHeader signature).length
    if signature.length ≤ 27 then
      stub.pc = coreAMD64MemmovePLTBase ∧ stub.regs 5 = pushObject + width ∧
      stub.regs 7 = pushObject + width + word signature.length ∧
      stub.regs 6 = pushObject + width ∧ stub.regs 2 = 0
    else
      stub.pc = coreAMD64PrevectorChangeBase ∧ stub.regs 5 = width ∧ stub.regs 13 = width ∧
      stub.regs 7 = pushObject ∧
      stub.regs 6 = word (Spend.signatureCapacity (Script.pushEncoding signature).length)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- With at most 27 signature bytes the linked call requests an
empty shift from the first free byte to the new end. -/
theorem AtCapacity.direct
    (h : AtCapacity signature ptr y x)
    (header : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (short : signature.length ≤ 27) : ∃ stub, PayloadCall signature ptr x stub := by
  have pc := h.pc
  rw [ite_eq_left short] at pc
  have ex := header.marker.start.start.exec
  have code := header.image
  rw [← h.mem] at code
  obtain ⟨_, a, before, next, fs, mem, rsp, obj, endAt, src, len, hi, zero⟩ :=
    inlineEnd (f := x.flags) (fs := x.fsBase) code ex h.dst h.width.1
  rw [← pc] at before
  have path : CheckedTrace permissions x a := before
  rw [← mem] at code
  obtain ⟨_, stub, steps, target, tls, saved, top, dst, atEnd, lo, n, last, dest, first, count⟩ :=
    shiftPayload (f := a.flags) (fs := a.fsBase) code ex
      (rsp.trans h.top) endAt (len.trans h.source.2.1) (by omega) (zero.trans h.count)
      (writable (by decide) (by decide))
  rw [← next] at steps
  refine ⟨stub, path.trans steps, ?_, top, tls.trans (fs.trans h.tls), dst.trans obj,
    ⟨lo.trans (src.trans h.source.1), n, last.trans (hi.trans h.source.2.2)⟩, ?_⟩
  · rw [saved, mem, bodyLink, ite_eq_left short]
  dsimp only
  rw [ite_eq_left short]
  exact ⟨target, atEnd, dest, first, count⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
