import BtcLean.Impl.ISA.X86.EvalLegacyOutputCount
import BtcLean.Impl.ISA.X86.EvalLegacyModeSetup

/-!
  # Output mode and measured counts

  The stored base type selects the linked CompactSize call. The
  single-output mode takes its count from the selected input index.

  Checked claims:
  * The two saved-mode tests implement NONE and SINGLE for all method bytes.
  * A bounded index plus one has its exact value in the low count register.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

open BtcLean.Script.Sighash (isNone isSingle)


/-- The two low-word comparisons recover the base mode of the
original method, irrespective of its upper bits. -/
theorem outputModes (method : UInt8) :
    (resize false (baseType method) == 2) = isNone method.toUInt32 ∧
    (resize false (baseType method) == 3) = isSingle method.toUInt32 := by
  simp only [isNone, isSingle, Script.Sighash.baseType, baseType, resize]
  bv_decide

/-- The measured count fits without truncation in a 32-bit register. -/
theorem lowCount {n : Nat} (small : n ≤ 2 ^ 17) :
    ((word n).truncate 32).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.truncate,
    BitVec.zeroExtend]
  omega

/-- The selected index loaded at 32 bits supplies an exact count of
one more than the selected position. -/
theorem singleCount {i : Nat} (small : i + 1 ≤ 2 ^ 17) :
    ((((word i).truncate 32).zeroExtend 64 + 1).truncate 32).zeroExtend 64 = word (i + 1) := by
  rw [lowCount (n := i) (by omega)]
  rw [show word i + 1 = word (i + 1) by simp [word, BitVec.ofNat_add]]
  exact lowCount small

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
