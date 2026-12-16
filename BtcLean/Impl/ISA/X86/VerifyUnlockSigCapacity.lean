import BtcLean.Impl.ISA.X86.VerifyUnlockSigHeader
import BtcLean.Impl.ISA.X86.EvalSignatureShift

/-!
  # The measured signature controls prevector growth

  The serializer changes storage only if the complete encoding
  outgrows the inline buffer. Width comes from the script count
  and the payload length comes from the signature vector.

  Checked claims:
  * Payloads through 27 bytes stay inline and all larger payloads grow.
  * The source, stack and completed header survive the size comparison.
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

/-- The builder keeps the measured range and current header width
on both sides of the checked capacity comparison. -/
structure AtCapacity (signature : List UInt8) (ptr : Word) (y x : State) : Prop where
  /-- The branch was reached from the completed header. -/
  trace : CheckedTrace permissions y x
  /-- A 28-byte payload already requires growth. -/
  pc : x.pc = coreAMD64BuildSignatureScriptBase + if signature.length ≤ 27 then 133 else 480
  /-- No memory changes during the size check. -/
  mem : x.mem = y.mem
  /-- The thread pointer still addresses the original canary. -/
  tls : x.fsBase = 0x6000
  /-- RSP points to the builder's local frame. -/
  top : x.regs 4 = builderSP
  /-- RBX keeps the destination script address. -/
  dst : x.regs 3 = pushObject
  /-- RBP and R13 retain the active direct size. -/
  width : x.regs 5 = word (Spend.signatureHeader signature).length ∧
    x.regs 13 = word (Spend.signatureHeader signature).length
  /-- The source length and both original pointers are live. -/
  source : x.regs 12 = ptr ∧ x.regs 14 = word signature.length ∧
    x.regs 15 = ptr + word signature.length
  /-- EAX holds the entire encoding length. -/
  total : x.regs 0 = word (Script.pushEncoding signature).length
  /-- End insertion moves no existing bytes. -/
  count : x.regs 2 = 0

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original signature bounds and the actual completed header
select the inline or external continuation without changing memory. -/
theorem SignatureHeader.capacity
    (h : SignatureHeader hash signature key array ptr address v u entry s t z out y)
    (bound : signature.length ≤ 520) : ∃ x, AtCapacity signature ptr y x := by
  obtain ⟨pc, count, _, _, vector, _⟩ := h.payload bound
  have small : (Spend.signatureHeader signature).length ≤ 3 := by
    rw [Spend.signatureHeader_length bound]
    split_ifs <;> decide
  obtain ⟨_, x, trace, dest, tls, mem, top, dst, width, lo, keep, len, hi, total, zero⟩ :=
    payloadSpace (f := y.flags) (fs := y.fsBase) h.image h.marker.start.start.exec
      h.ready.args.1 h.ready.args.2 h.marker.bounds.1 vector.1.1 vector.1.2.1
      count (readable (by decide)) small bound
  rw [← pc] at trace
  rw [← List.length_append, ← Spend.signaturePush bound] at total dest
  refine ⟨x, trace, ?_, mem, tls.trans h.ready.tls, top.trans h.ready.top, dst,
    ⟨width, keep⟩, ⟨lo, len, hi⟩, total, zero⟩
  have direct := not_congr (Spend.signatureGrowth bound)
  simp only [not_lt] at direct
  simp only [dest, direct]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
