import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreHeapEntry
import BtcLean.Impl.ISA.RV64.Served

/-!
  # A call from RV64 code to a library function

  A call instruction puts the return address in RA and jumps to the entry.
  The memory is the caller's.

  Checked claims:
  * The entry conditions hold whenever the caller owns enough aligned stack.
  * A return lands on the return site with the same live registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open CoreSha (Back saved)

/-- The state at the entry `pc` after a call from a routine with stack
pointer `sp`, return address `back` and memory `m`. -/
structure Calling (sp : Word) (g : Nat → Word) (m : Memory) (pc back : Word) (u : State) :
    Prop where
  /-- The entry of the called function. -/
  pc : u.pc = pc
  /-- The call does not write to memory. -/
  mem : u.mem = m
  /-- The return address. -/
  link : u.regs 1 = back
  /-- The stack pointer. -/
  top : u.regs 2 = sp
  /-- The live values in the callee-saved registers. -/
  kept : ∀ j ∈ saved, u.regs j = g j

variable {p : Permissions} {sp pc back : Word} {g : Nat → Word} {m : Memory} {u v : State}
  {depth : Nat}

/-- An aligned caller with enough stack meets the entry conditions. -/
theorem Calling.entry (h : Calling sp g m pc back u) (aligned : sp.toNat % 16 = 0)
    (even : back.toNat % 2 = 0) (read : Span p.readable (sp - BitVec.ofNat 64 depth) depth)
    (write : Span p.writable (sp - BitVec.ofNat 64 depth) depth) : AbiEntry p depth u :=
  ⟨by rwa [h.top], by rwa [h.link], by rw [h.top]; exact ⟨read, write⟩⟩

/-- A return resumes the caller behind the call. -/
theorem Calling.returned (h : Calling sp g m pc back u) (ret : Back u v) :
    CallSite sp g back v :=
  ⟨ret.pc.trans h.link, ret.top.trans h.top, fun j mem => (ret.kept j mem).trans (h.kept j mem)⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
