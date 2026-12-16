import SailExecuteKeyLiteralThrough
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualCompared

/-!
  # The five RV64 images on the equality path

  Only the opcode handlers, stack removal, comparison trampoline
  and comparison body execute before the returned bit. Restrict
  fetches to those images.

  Checked claims:
  * Each fetch stays within a single certified image.
  * All five images have Sail agreement at every decodable halfword.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)

set_option maxRecDepth 65536

/-- The only client instructions on the way to the equality result. -/
inductive CompareImages : Word → Array (BitVec 8) → Prop where
  | handler : CompareImages btcdRV64OpcodeEqualVerifyBase btcdRV64OpcodeEqualVerify
  | equal : CompareImages btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual
  | pop : CompareImages btcdRV64NipNBase btcdRV64NipN
  | jump : CompareImages btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline
  | compare : CompareImages btcdRV64MemEqualBase btcdRV64MemEqual

/-- The equality trace executes only from its certified images. -/
abbrev comparePolicy : Permissions := withinImages ram CompareImages

/-- No fetch can straddle two images of the equality path. -/
theorem compareClosed : ClosedImages CompareImages := by
  intro a code part
  cases part
  case equal => exact .inr (by decide +kernel)
  all_goals
    left
    intro b bytes member
    cases member <;> decide +kernel

/-- Every decodable halfword in each of the five images agrees with Sail. -/
theorem compareFetches {a : Word} {code : Array (BitVec 8)} (member : CompareImages a code) :
    ∃ fuel, everyHalfword code 0 fuel = true := by
  have proof {image : Array (BitVec 8)} (yes : everyHalfword image 0 (image.size / 2) = true) :
      ∃ fuel, everyHalfword image 0 fuel = true := ⟨_, yes⟩
  cases member
  case pop => exact return_fetches .nip
  all_goals apply proof; decide +kernel

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.compareClosed
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.compareFetches

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
