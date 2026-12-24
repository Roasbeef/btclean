import BtcLean.Impl.ISA.X86.VerifyNullSavedFirst

/-!
  # Skipping the null second header of the saved x86-64 stack

  The loop returns to its cursor increment with the second slot
  selected when that slot has no payload. The saved end then stops it.

  Checked claims:
  * The null second header issues no delete and changes no memory.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base sp fs src dst finish : Word} {ok : Bool}

local macro "pairRegs " top:ident bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$top:term, $bp:term, VectorFrame.zeroAdd, VectorFrame.addZero, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

/-- The second saved payload is null. The cursor reaches the saved end
without another sized delete. -/
theorem skipSavedSecond (mapped : Mapped base part m)
    (access : UserSpan p.readable sp 2632)
    (leave : Leaving sp src finish ok r) (start : r 14 = dst) (cursor : r 15 = dst)
    (stop : readLE m (sp + 1960#64) 8 = dst + 48)
    (read : UserSpan p.readable (dst + 24) 24)
    (value : readLE m (dst + 24) 8 = 0) (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base + 692, r, f, m, fs⟩ (fun t =>
      t.pc = base + 692 ∧ t.fsBase = fs ∧ Leaving sp src finish ok t.regs ∧
      t.regs 14 = dst ∧ t.regs 15 = dst + 24 ∧ t.mem = m) := by
  obtain ⟨top, bp, first, last, result⟩ := leave
  x86_block mapped
  pairRegs top bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [cursor, stop, ite_eq_left (by simp)]
  x86_block mapped
  pairRegs top bp
  rw [value, ite_eq_left (by simp)]
  exact ⟨by simpa using read.field 0 8 (by decide), (ex.2 692 (by decide)).1,
    _, .refl, rfl, rfl, ⟨top, bp, first, last, result⟩, start, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Verify
