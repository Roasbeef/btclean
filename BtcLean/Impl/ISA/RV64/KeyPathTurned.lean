import BtcLean.Impl.ISA.RV64.KeyPathCalled

/-!
  # The return from verifyWitnessProgram to Step for a Taproot output on RV64

  This module names the state in which Step tests the error of
  verifyWitnessProgram.

  Checked claims:
  * The module contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)


/-- Step has the verdict of the key spend. -/
structure KeyTurned (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word) (I : Word → Prop)
    (vm o : Word) (cost : Nat) (ok : Prop) (m : Memory) (t : State) : Prop where
  /-- Step tests the returned error. -/
  pc : t.pc = btcdRV64EngineStepBase + 768
  /-- The stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- The error is nil exactly if the signature is valid. -/
  verdict : t.regs 10 = 0 ↔ ok
  /-- The frame of Step, with its inputs unchanged. -/
  frame : GoFrame p H a g I m t.mem
  /-- The heap that was spent. -/
  grown : H.Grown cost m t.mem
  /-- The engine names the third script, and it has two scripts. -/
  index : readLE t.mem (vm + 152) 8 = 2 ∧ readLE t.mem (vm + 136) 8 = 2
  /-- The Taproot data can be read. It lies outside the engine and outside the
  slot that the last check uses. -/
  object : Span p.readable o 72 ∧ o ≠ 0 ∧ DisjointRead o 72 vm 440 ∧
    DisjointRead (a.sp + 208) 48 o 72
  /-- The engine holds it. -/
  held : readLE t.mem (vm + 424) 8 = o
  /-- After a nil error it has the mark that the spend succeeds. -/
  marked : t.regs 10 = 0 → readLE t.mem (o + 64) 1 = 1
  /-- The words of Step's frame above the argument space are unchanged. -/
  slot : ∀ off, off = 0 ∨ 40 ≤ off → off + 8 ≤ a.top →
    readLE t.mem (a.sp + word off) 8 = readLE m (a.sp + word off) 8

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
