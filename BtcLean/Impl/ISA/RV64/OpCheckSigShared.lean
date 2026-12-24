import BtcLean.Impl.ISA.RV64.OpCheckSigCall
import BtcLean.Impl.ISA.RV64.ExecuteZeroFrame
import BtcLean.Impl.ISA.StackSpared

/-!
  # The memory around a call of the RV64 CHECKSIG opcode

  The dispatcher, executeOpcode, Step and the loop have their frames above the
  frame of the opcode. The live bytes are those that the caller of the engine
  relies on. The constructor has allocated the engine, the pair of script
  slices and the main stack.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Execute (dispatchBase)

/-- The opcode and the runtime leave the memory of the callers alone. -/
structure Shared (H : GoHeap) (a : StackArea) (live : Word → Prop) (old vm pair main : Word)
    (m : Memory) : Prop where
  /-- The frame of the opcode is directly below the frame of the dispatcher. -/
  place : a.sp + 1056 = dispatchBase old
  /-- The runtime's view of the stack. -/
  used : a.Used H m
  /-- The frames of all callers up to the wrapper are in use. -/
  frames : Span (H.live m) (dispatchBase old) 472
  /-- The frames above the argument slots of the dispatcher. -/
  upper : Span (a.Spared H m) (dispatchBase old + 104) 368
  /-- The live bytes outside the frame of the wrapper. -/
  live : ∀ b n, Span live b n → DisjointRead old 296 b n → Span (a.Spared H m) b n
  /-- The engine. -/
  engine : Span (a.Spared H m) vm 440
  /-- The pair of script slices. -/
  pair : Span (a.Spared H m) pair 48
  /-- The slots of the main stack. -/
  items : Span (a.Spared H m) main (24 * 1003)

end BtcLean.Impl.ISA.RV64.OpCheckSig
