import BtcLean.Impl.ISA.X86.CoreTaprootKeyCode

/-!
  # The indirect call of the Schnorr check on x86-64

  VerifyWitnessProgram loads the method of the checker into R10 and calls
  it.

  Checked claims:
  * The call goes to the address in R10 with the return link on the stack.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Witness (Linked programEntry)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp : Word} {r : Nat → Word} {f : Flags}

/-- The call through R10. -/
theorem keyTransfer (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (canonical : (r 10).toNat < 2 ^ 47) :
    CheckedArrives p ⟨programEntry + 1541, r, f, m, fs⟩ (fun t =>
      t.pc = r 10 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 18446744073709551592#64 ∧
      (∀ j, j ≠ 4 → t.regs j = r j) ∧
      t.mem = storeLE 8 m (sp + 18446744073709551592#64) (programEntry + 1544)) := by
  have ex := (linkedPiece linked .key).2
  replace linked := (linkedPiece linked .key).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1541 = Piece.key.base + 60 by decide]
  x86_steps 1 linked ex room [top]
  exact ⟨canonical, _, .refl, rfl, rfl, rfl, fun j other => by simp [put_apply, other], rfl⟩

end BtcLean.Impl.ISA.X86.CoreTaproot
