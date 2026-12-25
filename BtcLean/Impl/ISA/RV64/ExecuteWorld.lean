import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.RV64.ExecuteLoopEnv

/-!
  # The opcode loop beside the Go heap on RV64

  The opcode loop and the runtime calls use different descriptions of the
  same memory. The record joins them at one memory.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The loop, its stack area and its two objects at the memory `m`. The set
`I` holds all fixed inputs. -/
structure World (p : Permissions) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (old g vm pair main : Word) (depth : Nat) : Prop where
  /-- The premises of the loop. -/
  env : LoopEnv p I m old g vm pair main
  /-- The frames of Step, the loop and Execute, with the words of the caller
  that the constructor used. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m m
  /-- The area covers the deeper frames of the loop. -/
  deep : 400 ≤ depth
  /-- The engine. -/
  engine : GoOwned p H ⟨base old, depth, 392⟩ I vm 440 m
  /-- The array of the main stack. -/
  items : GoOwned p H ⟨base old, depth, 392⟩ I main (24 * 1003) m

end BtcLean.Impl.ISA.RV64.Execute
