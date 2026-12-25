import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.StackSpared
import BtcLean.Impl.ISA.X86.EngineAdvance

/-!
  # The memory around a call of the x86-64 CHECKSIG opcode

  The dispatcher, executeOpcode, Step and the loop have their frames above the
  frame of the opcode. The live bytes are those that the caller of the engine
  relies on. The constructor has allocated the engine, the pair of script
  slices and the main stack.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.X86.NewEngine (child)

/-- The stack area of the opcode. The dispatcher has pushed the return address
72 bytes below the frames of the loop. -/
def area (old : Word) (depth : Nat) : StackArea := ⟨child old - 72, depth, 48⟩

/-- The opcode and the runtime leave the memory of the callers alone. -/
structure Shared (H : GoHeap) (depth : Nat) (live : Word → Prop) (old vm pair main : Word)
    (m : Memory) : Prop where
  /-- The runtime's view of the stack. -/
  used : (area old depth).Used H m
  /-- The frames of all callers are in use. -/
  frames : Span (H.live m) (child old) 440
  /-- The frames that the callers read again. -/
  upper : Span ((area old depth).Spared H m) (child old + 32) 408
  /-- The live bytes outside the frame of the wrapper. -/
  live : ∀ b n, Span live b n → DisjointRead old 296 b n → Span ((area old depth).Spared H m) b n
  /-- The engine. -/
  engine : Span ((area old depth).Spared H m) vm 440
  /-- The pair of script slices. -/
  pair : Span ((area old depth).Spared H m) pair 48
  /-- The slots of the main stack. -/
  items : Span ((area old depth).Spared H m) main (24 * 1003)

end BtcLean.Impl.ISA.X86.OpCheckSig
