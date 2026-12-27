import BtcLean.Impl.ISA.X86.Chain.Go.TokenLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Runtime

/-!
  # The library function of the script tokenizer in the simple library on x86-64

  The function that joins strings returns an empty string.

  Checked claims:
  * `tokenLibrary`: the contract for the script tokenizer holds.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Chain.Model (Grows)
open Go Wide

variable {serve : Word → State → State}

/-- The simple library meets the contract of the script tokenizer. -/
theorem tokenLibrary (join : serve 0x46dbc0#64 = print) : TokenLibrary (program serve) where
  concat4 S r f m fs ready _ _ _ _ _ _ _ :=
    leads_back join rfl ready (Grows.refl.le (Nat.zero_le _)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨Nat.zero_le _, fun _ hit => absurd hit (Nat.not_lt_zero _),
        take_owned (m := m) (n := 0) 1 rfl (Nat.zero_le _)⟩

end BtcLean.Impl.ISA.X86.Chain.Model
