import BtcLean.Impl.ISA.RV64.Parse.HashPiece

/-!
  # The registers of Core's transaction hash on RV64

  Checked claims:
  * `HashRegs.held`: the registers survive a call.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open Chain Wide

/-- The registers that the function keeps between its loops. The flag for
witness data is in register 18. -/
structure HashRegs (r : Nat → Word) (cell flag : Word) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The stream. -/
  u9 : u 9 = r 11
  /-- The flag. -/
  u18 : u 18 = flag
  /-- The transaction. -/
  u19 : u 19 = r 10
  /-- The factor for the number of inputs. -/
  u22 : u 22 = 5675921253449092805#64
  /-- The address of the guard. -/
  u23 : u 23 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

variable {r u w : Nat → Word} {cell flag : Word}

/-- The registers survive a call. -/
theorem HashRegs.held (h : HashRegs r cell flag u)
    (same : Keeps [2, 3, 4, 9, 18, 19, 22, 23, 26, 27] w u) : HashRegs r cell flag w := by
  obtain ⟨u2, u9, u18, u19, u22, u23, kept⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩

end BtcLean.Impl.ISA.RV64.Parse
