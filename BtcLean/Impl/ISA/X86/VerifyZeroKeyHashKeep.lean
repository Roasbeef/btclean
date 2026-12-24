import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashExtend
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralKeep

/-!
  # External reads after hash publication

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * Publication keeps the protected caller reads outside the scratch area.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

/-- The complete suffix of the hash handler preserves each external
read, even when the same heap address is released and reused. -/
theorem ZeroKeyHashComplete.external
    (h : ZeroKeyHashComplete hash signature array fresh call result ended)
    (safe : External a n) : readLE ended.mem a n = readLE result.mem a n := by
  obtain ⟨copied, released, after, ⟨returned, request, alloc, stub, base, reserve, transfer, done⟩,
    del, step⟩ := h.via
  have link : DisjointRead (sp - 8) 8 a n := safe.2.storeField 4096 8 (by decide)
  have frame := safe.1.2.2.1
  have head : DisjointRead (sp + 1992#64) 8 a n := frame.storeField 1992 8 (by decide)
  have slot := ((base.stack.apart safe.1.1).field 48 24 (by decide)).flip.storeField 8 8
    (by decide)
  rw [step.2.2.1, del.readAt link (frame.storeField 56 8 (by decide)) head slot,
    (done.kept reserve transfer).low base.release.slots safe.1.1 link,
    base.release.readAt head]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
