import BtcLean.Impl.ISA.X86.Chain.Go.DigestLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.HashLibrary

/-!
  # The single hash in the simple library on x86-64

  Checked claims:
  * `digestLibrary`: the simple library meets the contract of `Sum256`.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.Model (bytesAt bytesAt_eq)
open Go Wide

/-- `Sum256` writes the hash of the slice in RAX and RBX. -/
def digest : State → State :=
  putText fun s => Sha256.sha256 (bytesAt s.mem (s.regs 0) (s.regs 3).toNat)

variable {serve : Word → State → State}

/-- The simple library meets the contract of `Sum256`. -/
theorem digestLibrary (one : serve 0x5876e0#64 = digest) : DigestLibrary (program serve) where
  sum256 S r f m fs bytes ready size small _ value := by
    refine leads_putText one ready ?_ ?_ ?_
    · exact (Sha256.sha256_length bytes).trans_le (by decide)
    · exact (Sha256.sha256_length bytes).trans_lt (by decide)
    · dsimp only
      rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), bytesAt_eq value]

end BtcLean.Impl.ISA.X86.Chain.Model
