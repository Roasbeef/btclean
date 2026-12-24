import BtcLean.Impl.ISA.RV64.OpCheckSigCall
import BtcLean.Impl.ISA.StackPush
import BtcLean.Impl.ISA.GoStack

/-!
  # The state after the RV64 CHECKSIG opcode has pushed its result

  The opcode returns a nil error. The true item is a new byte array that
  holds one. The false item is the empty slice.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The return of the opcode with the given verdict on top of `d` items. -/
structure Pushed (p : Permissions) (H : GoHeap) (a : StackArea) (c : Call) (main : Word)
    (d : Nat) (bit : Bool) (spent : Nat) (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 1056
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The return link in the caller's frame is unchanged. -/
  outer : readLE t.mem (a.sp + 1056) 8 = c.outer
  /-- The returned error is nil. -/
  nil : t.regs 10 = 0 ∧ t.regs 11 = 0
  /-- After the steps of the opcode, the four words of the push are stored. -/
  pushed : ∃ (heap : Memory) (ptr : Word), a.Step H spent m heap ∧
    t.mem = StackPush.write heap c.vm main d ptr (word bit.toNat) (word bit.toNat) ∧
    if bit then Span p.readable ptr 1 ∧ heap ptr = 1 ∧ ¬H.live m ptr ∧ H.live heap ptr
    else ptr = 0

end BtcLean.Impl.ISA.RV64.OpCheckSig
