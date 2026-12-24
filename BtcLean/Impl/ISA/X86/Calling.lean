import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.SysVEntry
import BtcLean.Impl.ISA.X86.Served
import BtcLean.Impl.ISA.Changes

/-!
  # A call from x86-64 code to a library function

  A call instruction pushes the return link below the stack pointer and
  jumps to the entry. The state there is the caller's memory with that
  one store on top.

  Checked claims:
  * The pushed link meets the SysV entry conditions whenever the caller
    owns enough aligned stack.
  * A SysV return lands on the return site with the same live registers.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Back)

/-- The state at the entry `pc` after a call from a routine with stack
pointer `sp`, return address `back` and memory `m`. -/
structure Calling (sp fs : Word) (g : Nat → Word) (m : Memory) (pc back : Word) (u : State) :
    Prop where
  /-- The entry of the called function. -/
  pc : u.pc = pc
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The return link is the only further store. -/
  mem : u.mem = storeLE 8 m (sp - 8) back
  /-- The stack pointer addresses the link. -/
  top : u.regs 4 = sp - 8
  /-- The live values in the callee-saved registers. -/
  kept : ∀ j ∈ calleeSaved, u.regs j = g j

variable {p : Permissions} {sp fs pc back : Word} {g : Nat → Word} {m : Memory} {u v : State}
  {depth : Nat}

/-- The return address reads back at the entry. -/
theorem Calling.link (h : Calling sp fs g m pc back u) : readLE u.mem (u.regs 4) 8 = back := by
  rw [h.top, h.mem, Scan.read_eight]

/-- An aligned caller with enough stack meets the entry conditions. -/
theorem Calling.entry (h : Calling sp fs g m pc back u) (df : u.directionFlag = false)
    (aligned : sp.toNat % 16 = 0) (user : back.toNat < 2 ^ 47)
    (read : UserSpan p.readable (sp - 8 - BitVec.ofNat 64 depth) (depth + 8))
    (write : UserSpan p.writable (sp - 8 - BitVec.ofNat 64 depth) (depth + 8)) :
    SysVEntry p depth u := by
  have at_ : sp - 8 - BitVec.ofNat 64 depth + BitVec.ofNat 64 depth = sp - 8 :=
    BitVec.sub_add_cancel _ _
  refine ⟨?_, ⟨?_, by rw [h.link]; exact user⟩, df, ?_⟩
  · rw [h.top, BitVec.toNat_sub]
    change (2 ^ 64 - 8 + sp.toNat) % 2 ^ 64 % 16 = 8
    omega
  · rw [h.top]
    exact at_ ▸ read.field depth 8 le_rfl
  · rw [h.top]
    constructor
    · simpa using read.field 0 depth (by omega)
    · simpa using write.field 0 depth (by omega)

/-- A SysV return resumes the caller behind the call. -/
theorem Calling.returned (h : Calling sp fs g m pc back u) (ret : Back u v) :
    CallSite sp fs g back v :=
  ⟨ret.pc.trans h.link, by rw [ret.top, h.top, BitVec.sub_add_cancel],
    fun j mem => (ret.kept j mem).trans (h.kept j mem), ret.tls.trans h.tls, ret.direction⟩

end BtcLean.Impl.ISA.X86
