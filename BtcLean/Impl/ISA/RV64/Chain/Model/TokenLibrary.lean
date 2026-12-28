import BtcLean.Impl.ISA.RV64.Chain.Go.TokenLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Runtime

/-!
  # The library functions of the script tokenizer in the model

  The function that joins strings returns an empty string.

  Checked claims:
  * `tokenLibrary`: the contracts for the script tokenizer hold.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word State)
open Go Wide

variable {serve : Word → State → State}

/-- The simple library meets the contracts of the script tokenizer. -/
theorem tokenLibrary (three : serve 0x81e38#64 = barrier) (join : serve 0x68150#64 = print) :
    TokenLibrary (program serve) where
  barrier3 := leads_barrier three (by decide)
  concat4 S r m ready _ _ _ _ _ _ _ :=
    leads_serve join .refl ((Grows.refl.le (Nat.zero_le _)).returned rfl rfl
      ⟨Nat.zero_le _, fun _ hit => absurd hit (Nat.not_lt_zero _),
        take_owned (m := m) (n := 0) 1 rfl (Nat.zero_le _)⟩)

end BtcLean.Impl.ISA.RV64.Chain.Model
