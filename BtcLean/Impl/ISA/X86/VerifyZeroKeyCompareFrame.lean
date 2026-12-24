import BtcLean.Impl.ISA.X86.VerifyZeroKeyOperands
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupCompare

/-!
  # Keeping the original checker across both operand releases

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The comparison and deletes preserve every caller input needed by OP_CHECKSIG.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {hash signature : List UInt8} {address : Word}
  {call result ended checked target invoked out back : State} {array fresh : Word}

/-- The checked comparison and both releases preserve every
protected read from the handler entry. -/
theorem comparisonZeroKeyKeeps
    (tested : ZeroKeyCompared hash signature array fresh target back out)
    (released : ZeroKeyOperands hash signature array fresh target out u) :
    LiteralKeeps target.mem u.mem := by
  obtain ⟨_, first, second⟩ := released.via
  intro a n gap
  have link := gap.2.1.storeField 4096 8 (by decide)
  have main := gap.2.2.2.2.1.storeField 8 8 (by decide)
  rw [second.readAt link main, first.readAt link main, tested.frame _ _ gap.2.1]

variable [supplied : Core.CallerMemory (BitVec 64)]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
