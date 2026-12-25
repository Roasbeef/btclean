import BtcLean.Impl.ISA.RV64.MultisigPaused

/-!
  # The state after btcd's RV64 opcodeCheckMultiSig has pushed its answer

  The opcode returns a nil error. The true item is a new byte array that
  holds one. The false item is the empty slice.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The return of the opcode with the given answer on top of the main stack. -/
structure Pushed (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp : Word) (depth : Nat)
    (c : Call) (start : Memory) (bit : Bool) (cost : Nat) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = sp + 600
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The return link in the caller's frame is unchanged. -/
  outer : readLE t.mem (sp + 600) 8 = c.outer
  /-- The returned error is nil. -/
  nil : t.regs 10 = 0 ∧ t.regs 11 = 0
  /-- After the steps of the opcode, the four words of the push are stored. -/
  pushed : ∃ (heap : Memory) (ptr : Word),
    Paused p H I sp depth c start c.below (c.ops + c.keys.length) cost [] heap ∧
    t.mem = StackPush.write heap c.vm c.main c.below ptr (word bit.toNat) (word bit.toNat) ∧
    if bit then Span p.readable ptr 1 ∧ heap ptr = 1 ∧ ¬H.live start ptr ∧ H.live heap ptr
    else ptr = 0

end BtcLean.Impl.ISA.RV64.Multisig
