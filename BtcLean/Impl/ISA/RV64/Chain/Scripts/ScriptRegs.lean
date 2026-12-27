import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
# The registers of `CheckInputScripts`

Five saved registers hold arguments for the whole function.

Checked claims:

* `ScriptRegs.after`: the registers survive code that keeps them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {r u w : Nat → Word}

/-- The registers after the prologue. -/
structure ScriptRegs (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 752#64
  /-- The view. -/
  u9 : u 9 = r 12
  /-- The vector for checks by other threads, which is null. -/
  u18 : u 18 = 0#64
  /-- The transaction. -/
  u19 : u 19 = r 10
  /-- The data object. -/
  u22 : u 22 = r 16
  /-- The option to store signature checks. -/
  u23 : u 23 = r 14
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r

/-- The registers survive code that keeps them. -/
theorem ScriptRegs.after (h : ScriptRegs r u) (same : Keeps [2, 3, 4, 9, 18, 19, 22, 23] w u) :
    ScriptRegs r w :=
  ⟨(same 2 (by decide)).trans h.u2, (same 9 (by decide)).trans h.u9,
    (same 18 (by decide)).trans h.u18, (same 19 (by decide)).trans h.u19,
    (same 22 (by decide)).trans h.u22, (same 23 (by decide)).trans h.u23,
    fun k mem => (same k (by revert k; decide)).trans (h.kept k mem)⟩

end BtcLean.Impl.ISA.RV64.Chain
