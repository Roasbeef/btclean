import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.X86.ExecuteRebase

/-!
  # The opcode loop beside the Go heap on x86-64

  The opcode loop and the runtime calls use different descriptions of the
  same memory. The record joins them at one memory. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

/-- The base of Step's frame. -/
def base (old : Word) : Word := child old + 128

/-- The stack area of the loop. It covers the frames of Step, the loop and
Execute, with the words of the caller that the constructor used. -/
abbrev loopArea (old : Word) (depth : Nat) : StackArea := ⟨base old, depth, 400⟩

/-- The premises of the loop count a part of the constructor's frame as
live. No step of the loop relies on these bytes. -/
def Around (I : Word → Prop) (old x : Word) : Prop := I x ∨ (x - (old + 72)).toNat < 224

/-- The loop, its stack area and its two objects at the memory `m`. The set
`I` holds all fixed inputs. -/
structure World (p : Permissions) (H : GoHeap) (I : Word → Prop) (m : Memory)
    (old g vm pair main : Word) (depth : Nat) : Prop where
  /-- The premises of the loop. -/
  env : LoopEnv p (Around I old) m old g vm pair main
  /-- The stack area with the inputs. -/
  frame : GoFrame p H (loopArea old depth) g I m m
  /-- The area covers the deeper frames of the loop. -/
  deep : 400 ≤ depth
  /-- The engine. -/
  engine : GoOwned p H (loopArea old depth) I vm 440 m
  /-- The array of the main stack. -/
  items : GoOwned p H (loopArea old depth) I main (24 * 1003) m

end BtcLean.Impl.ISA.X86.Execute
