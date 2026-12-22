import BtcLean.Impl.ISA.X86.VerifyNullCompareEntry
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupCompare

/-!
  # The comparison and original signature checker share an execution

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * The reached comparison operands come from the actual literal and digest.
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

/-- The two original operands reach the resolved import with a
valid ABI and the original caller retained at the handler. -/
theorem NullLiteralPath.compare [supplied : Core.CallerMemory (BitVec 64)]
    (h : NullLiteralPath flags hash key s ended checked)
    (pushed : NullCommitment hash key (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result checked)
    (size : hash.length = 20) :
    ∃ target invoked, NullFromLiteral hash key checked target ∧
      AtNullCompare hash key (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result target invoked ∧
      LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) ∧
      NullOriginal flags key s target.mem := by
  obtain ⟨target, route, prior, kept, _⟩ := h.equal pushed size
  obtain ⟨invoked, request⟩ := prior.request size
  obtain ⟨left, right⟩ := prior.operands size request
  have site : AtNullCompare hash key (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result target invoked :=
    ⟨prior, request, left, right, Core.Memcmp.Response.possible _ _ _ _,
      fun _ reply => reply.zero size request left right⟩
  exact ⟨target, invoked, route, site, site.library, kept⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
