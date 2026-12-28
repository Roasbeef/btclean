import BtcLean.Impl.ISA.RV64.Chain.Go.DigestLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.HashLibrary

/-!
  # The single hash in the simple library

  Checked claims:
  * `digestLibrary`: the simple library meets the contract of `Sum256`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go Wide

/-- `Sum256` writes the hash of the slice in X10 and X11. -/
def digest : State → State :=
  putText fun s => Sha256.sha256 (bytesAt s.mem (s.regs 10) (s.regs 11).toNat)

variable {serve : Word → State → State}

/-- The simple library meets the contract of `Sum256`. -/
theorem digestLibrary (one : serve 0x13e500#64 = digest) : DigestLibrary (program serve) where
  sum256 S r m bytes ready size small _ value := by
    refine leads_putText one ready ?_ ?_ ?_
    · exact (Sha256.sha256_length bytes).trans_le (by decide)
    · exact (Sha256.sha256_length bytes).trans_lt (by decide)
    · dsimp only
      rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), bytesAt_eq value]

end BtcLean.Impl.ISA.RV64.Chain.Model
