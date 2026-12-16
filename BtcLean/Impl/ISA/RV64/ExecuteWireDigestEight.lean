import BtcLean.Impl.ISA.RV64.ExecuteWireDigestSite

/-!
  # The RV64 signing digest load and store groups

  Checked claims:
  * Each complete group copies eight bytes, retaining the driver stack and both cursors.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.Tokenizer

variable {site src dst g : Word} {i : Nat}

/-- The eight linked copy pairs preserve the registers needed by the loop. -/
theorem driverEight (mapped : Mapped site driverBytes m)
    (ex : TextAccess p site driverBytes.size)
    (safe : DisjointRead (r 7) 8 site driverBytes.size)
    (read : Span p.readable (r 8) 8) (write : Span p.writable (r 7) 8)
    (gap : DisjointRead (r 7) 8 (r 8) 8) :
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = site + 64 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧ t.regs 7 = r 7 ∧
      Prefix m t.mem (r 8) (r 7) 8 8) := by
  have initial : Prefix m m (r 8) (r 7) 8 0 := Core.Copy.start
  rv_block mapped
  rw [← BitVec.add_zero (r 8), ← BitVec.add_zero (r 7)]
  apply transferByte mapped safe read write gap initial (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 7
    rv_block image
    apply transferByte mapped safe read write gap copied (by decide) (by decide)
    intro mem image copied
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, copied⟩

/-- The eight linked copy pairs preserve the registers needed by the loop. -/
theorem signerEight (mapped : Mapped site signerBytes m)
    (ex : TextAccess p site signerBytes.size)
    (safe : DisjointRead (r 10) 8 site signerBytes.size)
    (read : Span p.readable (r 7) 8) (write : Span p.writable (r 10) 8)
    (gap : DisjointRead (r 10) 8 (r 7) 8) :
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = site + 64 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 10 = r 10 ∧
      Prefix m t.mem (r 7) (r 10) 8 8) := by
  have initial : Prefix m m (r 7) (r 10) 8 0 := Core.Copy.start
  rv_block mapped
  rw [← BitVec.add_zero (r 7), ← BitVec.add_zero (r 10)]
  apply transferByte mapped safe read write gap initial (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 7
    rv_block image
    apply transferByte mapped safe read write gap copied (by decide) (by decide)
    intro mem image copied
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, copied⟩

end BtcLean.Impl.ISA.RV64.Execute
