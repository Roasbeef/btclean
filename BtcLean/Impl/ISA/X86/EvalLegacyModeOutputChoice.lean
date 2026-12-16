import BtcLean.Impl.ISA.X86.EvalLegacyModeOutputCount
import BtcLean.Impl.ISA.X86.EvalLegacyOutputTest
import BtcLean.Impl.ISA.X86.EvalLegacyOutputChoice

/-!
  # The effective output loop test

  The mode is read once at the first active output. Subsequent
  iterations retain the low byte in R14.

  Checked claims:
  * The first position has index and displacement zero.
  * Only earlier positions in SINGLE take the blank-output arm.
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

/-- The flag in the low byte of R14 controls blank substitution. -/
def singleFlag (method : UInt8) : BitVec 8 := if isSingle method.toUInt32 then 1 else 0

/-- The original masked method sets the low byte of R14 before the
first output choice. -/
theorem modeOutputStart {method : UInt8} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (mode : (readLE m (sp + 68) 4).truncate 32 = (baseType method).truncate 32)
    (read : UserSpan p.readable (sp + 68) 4) :
    CheckedArrives p ⟨base + 1938, r, f, m, fs⟩ (fun t =>
      t.pc = base + 2061 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      t.regs 15 = r 15 ∧ t.regs 13 = r 13 ∧ t.regs 12 = r 12 ∧
      (t.regs 14).truncate 8 = singleFlag method ∧ t.regs 3 = 0 ∧ t.regs 5 = 0) := by
  x86_block code
  have same := (outputModes method).2
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at same
  simp only [top, zeroAdd, mode,
    show ((3 : Word).truncate 32).zeroExtend 64 = 3 from rfl, same]
  refine ⟨read, (ex.2 2061 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, top, rfl, rfl, rfl, ?_, rfl, rfl⟩
  unfold singleFlag
  split <;> simp [put, BitVec.truncate]

/-- The selected position remains unchanged. Only earlier SINGLE
positions branch to the local blank output. -/
theorem modeOutputChoice {method : UInt8} {i j : Nat}
    (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (flag : (r 14).truncate 8 = singleFlag method)
    (read : UserSpan p.readable (sp + 24) 4)
    (selected : (readLE m (sp + 24) 4).truncate 32 = (word i).truncate 32)
    (index : r 3 = word j) (bound : i ≤ 2 ^ 17)
    (limit : isSingle method.toUInt32 → j ≤ i) :
    CheckedArrives p ⟨base + 2061, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if isSingle method.toUInt32 ∧ j < i then 1965 else 2067) ∧
      t.mem = m ∧ t.regs = r ∧ t.fsBase = fs) := by
  by_cases single : isSingle method.toUInt32
  case neg =>
    rw [singleFlag, ite_eq_right single] at flag
    simp only [ite_eq_right (show ¬ (isSingle method.toUInt32 ∧ j < i) from
      fun pair => single pair.1)]
    exact outputChoice code ex top flag read
  rw [singleFlag, ite_eq_left single] at flag
  have fits := (limit single).trans bound
  x86_block code
  simp only [top, zeroAdd, selected, index, lowCount bound, lowCount fits]
  refine ⟨read, ?_⟩
  by_cases same : i = j
  · subst j
    simp only [BEq.rfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl,
      and_false]
    exact ⟨(ex.2 2067 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  have ne : word i ≠ word j := by
    rw [BitVec.toNat_ne]
    simp only [word, BitVec.toNat_ofNat]
    omega
  have earlier := Nat.lt_of_le_of_ne (limit single) (Ne.symm same)
  simp only [ite_eq_left (show isSingle method.toUInt32 ∧ j < i from ⟨single, earlier⟩),
    beq_eq_false_iff_ne.mpr ne, Bool.not_false, ↓reduceIte]
  x86_block code
  simp (config := {decide := true}) only [flag, ↓reduceIte]
  exact ⟨(ex.2 1965 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
