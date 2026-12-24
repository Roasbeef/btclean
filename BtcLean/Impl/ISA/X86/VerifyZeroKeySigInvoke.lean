import BtcLean.Impl.ISA.X86.VerifyZeroKeySigLoop
import BtcLean.Impl.ISA.X86.VerifyUnlockSigRead

/-!
  # Invoking the reader on OP_CHECKSIG

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The final token is the original OP_CHECKSIG and consumes the remaining byte.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

open Eval.Payload (SecondCall ReadKeeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reader call receives the original lock script's one-byte
suffix and the entire existing vector. -/
theorem ZeroKeySigLoop.invoke (h : ZeroKeySigLoop hash array items checked next)
    (size : hash.length = 20) :
    CheckedArrives permissions next (fun start =>
      SecondCall coreAMD64EvalScriptBase sp 0x6000 (data + 24) (data + 25)
        (reader 20) 20 [172] next start (reader 20)) := by
  obtain ⟨last, rd, _⟩ := h.source.inputs (off := 24) (n := 1) size (by decide) (by decide)
  have code := region_mapped h.image 0 2048
  have ex := region_span (executable (a := coreAMD64EvalScriptBase)
    (n := coreAMD64EvalScript.size) (by decide) (by decide +kernel))
    (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code ex
  have run := Eval.Reader.enterWith (f := next.flags) (op := 172) (tail := []) code
    (readable (by decide)) h.regs.1 h.regs.2.1 h.fields.refs
    (by rw [h.regs.2.2]; exact last) (by rw [h.regs.2.2]; exact readable (by decide))
    (by rw [h.regs.2.2]; exact readable (by decide)) ex rd h.rest h.iter h.header
  obtain ⟨valid, regs, flags, trace, child, stop, it, dst, vec, saved, script, area,
      entry, link, clear, hdr, writes⟩ := run
  rw [← h.pc, ← h.tls] at trace
  exact ⟨by rw [h.pc]; exact valid, _, trace, ⟨rfl, child, it, stop, dst, vec,
    rfl, h.tls, saved.trans h.regs.2.1.symm, script⟩, area, entry, link, clear, hdr, writes⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
