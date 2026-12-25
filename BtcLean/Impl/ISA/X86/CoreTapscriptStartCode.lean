import BtcLean.Impl.ISA.X86.WitnessScriptLeaveCode

/-!
  # The way into the OP_SUCCESS scan on x86-64

  After the copy of the items, ExecuteWitnessScript stores the end of the
  copies and tests the signature version. For a tapscript it jumps to the
  scan at offset 574.

  Checked claims:
  * The test sends version 3 to the scan with all registers kept.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Witness (Linked executeEntry)
open BtcLean.Impl.ISA.X86.Witness.Execute

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp : Word} {r : Nat → Word} {f : Flags}

/-- A tapscript goes to the scan. -/
theorem tapStart (linked : Linked p m) (room : StackRoom p 67632 176 0 sp)
    (frame : r 5 = sp + 144#64) (version : readLE m (sp + 36#64) 4 = 3) :
    CheckedArrives p ⟨executeEntry + 320, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry + 574 ∧ t.fsBase = fs ∧ t.regs = r ∧
        t.mem = storeLE 8 m (sp + 72#64) (r 0)) := by
  have ex := (linkedPiece linked .check).2
  replace linked := (linkedPiece linked .check).1
  simp only [Piece.image] at linked ex
  rw [show executeEntry + 320 = Piece.check.base + 0 by decide]
  have same : (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) ==
    BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = true := by decide
  x86_steps 2 linked ex room [frame, version, same, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CoreTapscript
