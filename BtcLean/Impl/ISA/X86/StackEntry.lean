import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.ScriptStackEngine
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.LoopOpcode

/-!
  # The main stack at the entry of an opcode function on x86-64

  Checked claims:
  * The contract of the loop gives a function its frame, and it gives the main
    stack in the form that the stack methods use.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler (Items ground)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state of a function with `n` bytes of argument slots at its entry. The
main stack holds the items. -/
structure Opened (j : Job) (v : Visit) (n : Nat) (base : Word) (image : Array (BitVec 8))
    (s : State) (items : List Item) : Prop where
  /-- The bytes of the items are the main stack of the interpreter. -/
  bytes : v.st.stack = items.map Item.bytes
  /-- The stack in the engine. -/
  stack : Items (ground j v s.mem) items s.mem
  /-- The array has room for the opcode. -/
  few : items.length + adds v.op ≤ j.pl.rows
  /-- The frame of the function. -/
  enter : GoEnter j.p j.H j.need (8 + n) base image v.I s.mem s
  /-- The object of the main stack. -/
  owned : ScriptStack.Owned j.p j.H ⟨s.regs 4, j.need, 8 + n⟩ v.I (j.pl.vm + 288) j.pl.main
    j.pl.rows s.mem
  /-- The object holds the items. -/
  holds : ScriptStack.Holds s.mem (j.pl.vm + 288) j.pl.main j.pl.rows items
  /-- The heap has room for the function. -/
  room : j.fee ≤ j.H.room s.mem

variable {j : Job} {v : Visit} {n : Nat} {base : Word} {image : Array (BitVec 8)} {args : Args}
  {s : State}

/-- The contract of the loop at the entry of a function. -/
theorem Entered.opened (e : Entered j v base args s) (text : Linked j.p v.I s.mem (base, image))
    (fits : 8 + n ≤ 48) : ∃ items, Opened j v n base image s items := by
  have g := e.given
  obtain ⟨items, bytes, st, few⟩ := g.items
  have fits' : 8 + n ≤ v.a.top := by have := g.area.2; omega
  exact ⟨items, bytes, st, few,
    ⟨by rw [e.run.stack, e.run.thread]; exact e.run, text.2.2,
      by rw [e.run.stack]; exact e.canonical,
      by rw [e.run.stack, e.run.thread]; exact g.frame.enter g.area.1 fits'⟩,
    by rw [e.run.stack]; exact g.stage.owned g.holds.engine.write g.area.1 fits', g.stage.holds st,
    g.enough⟩

end BtcLean.Impl.ISA.X86.Loop
