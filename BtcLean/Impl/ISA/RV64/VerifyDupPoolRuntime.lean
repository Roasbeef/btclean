import BtcLean.Impl.ISA.RV64.VerifyDupPool
import BtcLean.Impl.ISA.RV64.EvalDupRuntime

/-!
  # Concrete runtime for the RV64 Core OP_DUP interpreter

  Checked claims:
  * The pool supplies every reached allocation, memmove and
    deletion request for the inherited nonempty item.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open SequencePool

variable {live : Word → Prop} {sp slot buf ptr : Word} {s t : State} {bytes : List UInt8}

/-- After the first interpreter returns with one item, the same service
can copy that item, grow the stack and retire the temporary. -/
theorem dupRuntime (low : Low live)
    (pushed : Verify.Pushed permissions live respond coreRV64EvalScriptBase 0x5300 sp
      buf slot ptr bytes s t)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520) (u : State) :
    Eval.Dup.Runtime permissions live respond coreRV64EvalScriptBase 0x5300
      (Verify.child sp) slot ptr bytes u :=
  ⟨fun _ _ _ => dupAllocate low pushed pos bound _, fun _ => moves _,
    fun _ _ => dupAppend low pushed bound, fun _ _ _ _ _ _ _ _ => dupReleases _ _ _ _ _⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
