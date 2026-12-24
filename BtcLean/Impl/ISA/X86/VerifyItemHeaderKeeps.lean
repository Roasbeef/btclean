import BtcLean.Impl.ISA.X86.VerifyItemHeader
import BtcLean.Impl.ISA.X86.VerifySavedPairCheckCaller

/-!
  # The interpreter data used after the signature helper with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The handler supplies these fields at the actual EvalChecksig call.
  * The copy loop and all header insertions keep these reads intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Span)
variable {flags : Script.Flags} {mid : Memory}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All three header branches preserve the caller fields from
EvalChecksig entry through the common capacity check. -/
theorem ItemSignatureHeader.keeps
    (h : ItemSignatureHeader hash signature key array ptr address s t z out y)
    (cap : AtCapacity signature ptr y x) : CheckKeeps s.mem x.mem := by
  apply h.marker.start.start.path.keeps.trans
  intro a k _ gap
  have stack := gap.storeField 3728 152 (by decide)
  have dest := gap.storeField 3960 32 (by decide)
  have insert := gap.storeField 3728 80 (by decide)
  have move := gap.storeField 3728 64 (by decide)
  rw [cap.mem, h.ready.frame _ _ insert dest, h.marker.returned.frame _ _ move dest]
  exact h.marker.start.called.kept (stack.storeField 72 72 (by decide))
    (stack.storeField 64 8 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
