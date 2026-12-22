import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupEqualEntry
import BtcLean.Impl.ISA.X86.VerifyUnlockAfterOperands

/-!
  # Comparison responses and release of both operand buffers

  The resolved comparison import receives the actual digest
  and the actual literal. Its ABI permits arbitrary high bits,
  caller-saved registers and private scratch on return. Both
  following sized deletes use the selected stack slots.

  Checked claims:
  * The low comparison word is zero precisely when the two byte strings agree.
  * The flag word, both frames and conditional backup survive these three calls.
  * Both operands are released before selecting the Boolean vector.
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

variable {flags : Script.Flags} {hash signature key : List UInt8} {address : Word}
  {call result ended checked target invoked out back : State} {array fresh : Word}

/-- The checked comparison and both releases preserve every
protected read from the handler entry. -/
theorem comparisonKeeps
    (tested : Compared hash signature key ptr address array fresh target back out)
    (released : ReleasedOperands hash signature key ptr address array fresh target out u) :
    LiteralKeeps target.mem u.mem := by
  obtain ⟨_, first, second⟩ := released.via
  intro a n gap
  have link := gap.2.1.storeField 4096 8 (by decide)
  have main := gap.2.2.2.2.1.storeField 8 8 (by decide)
  rw [second.readAt link main, first.readAt link main, tested.frame _ _ gap.2.1]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two original operands reach the resolved import with a
valid ABI and the original caller retained at the handler. -/
theorem LiteralPath.compare
    (h : LiteralPath flags hash signature key ptr address s ended checked)
    (pushed : PushedCommitment hash signature key ptr address (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result checked)
    (size : hash.length = 20) :
    ∃ target invoked, FromLiteral hash signature key ptr address checked target ∧
      AtCompare hash signature key ptr address (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result target invoked ∧
      LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
      Original flags signature key s target.mem := by
  obtain ⟨target, route, prior, kept, _⟩ := h.equal pushed size
  obtain ⟨invoked, request⟩ := prior.request size
  obtain ⟨left, right⟩ := prior.operands size request
  have site : AtCompare hash signature key ptr address (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result target invoked :=
    ⟨prior, request, left, right, Core.Memcmp.Response.possible _ _ _ _,
      fun _ reply => reply.zero size request left right⟩
  exact ⟨target, invoked, route, site, site.library, kept⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
