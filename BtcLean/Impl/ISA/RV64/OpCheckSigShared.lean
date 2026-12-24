import BtcLean.Impl.ISA.RV64.OpCheckSigCall
import BtcLean.Impl.ISA.RV64.ExecuteZeroFrame
import BtcLean.Impl.ISA.StackInput

/-!
  # The memory of the callers of the RV64 CHECKSIG opcode

  The dispatcher, executeOpcode, Step and the loop have their frames above the
  frame of the opcode. The live bytes are those that the caller of the engine
  relies on.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Execute (dispatchBase)

/-- The opcode and the runtime leave the memory of the callers alone. -/
structure Shared (p : Permissions) (H : GoHeap) (a : StackArea) (live : Word → Prop)
    (old : Word) (m : Memory) : Prop where
  /-- The frame of the opcode is directly below the frame of the dispatcher. -/
  place : a.sp + 1056 = dispatchBase old
  /-- The frames above the argument slots of the dispatcher. -/
  upper : Span (a.Input p H m) (dispatchBase old + 104) 368
  /-- The live bytes outside the frame of the wrapper. -/
  live : ∀ b n, Span live b n → DisjointRead old 296 b n → Span (a.Input p H m) b n

end BtcLean.Impl.ISA.RV64.OpCheckSig
