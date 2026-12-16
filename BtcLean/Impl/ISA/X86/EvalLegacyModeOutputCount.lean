import BtcLean.Impl.ISA.X86.EvalLegacyModeOutput
import BtcLean.Impl.ISA.Core.LegacyOutputModes

/-!
  # The effective output count call

  Each arm reaches the same count writer. NONE bypasses the later
  register test and returns directly to lock time.

  Checked claims:
  * The measured mode and the original index or vector bounds determine
    the exact count, loaded arguments and saved link.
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

/-- NONE jumps past the output loop after its sole CompactSize byte. -/
def outputResume (method : UInt8) : Word :=
  if isNone method.toUInt32 then 981 else 1929

/-- The checked caller submits the actual number of effective outputs
and keeps the count in R12 whenever the loop still needs it. -/
theorem modeOutputCount {tx : Word} {method : UInt8} {body : TxBody} {i : Nat}
    (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (arg : r 15 = tx) (top : r 4 = sp)
    (mode : (readLE m (sp + 68) 4).truncate 32 = (baseType method).truncate 32)
    (index : (readLE m (sp + 24) 4).truncate 32 = (word i).truncate 32)
    (read : UserSpan p.readable (sp + 68) 4) (chosen : UserSpan p.readable (sp + 24) 4)
    (header : UserSpan p.readable tx 40)
    (link : UserSpan p.writable (sp - 8) 8) (user : (base + -6447504).toNat < 2 ^ 47)
    (gap : (readLE m (tx + 32) 8).toNat =
      (readLE m (tx + 24) 8).toNat + 40 * body.outputs.val.length)
    (small : body.outputs.val.length ≤ 2 ^ 17)
    (regular : ¬(isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i)) :
    let n := Legacy.outputCount body i method.toUInt32
    CheckedArrives p ⟨base + 960, r, f, m, fs⟩ (fun t =>
      t.pc = base + -6447504 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp - 8) (base + outputResume method) ∧ t.regs 4 = sp - 8 ∧
      t.regs 15 = tx ∧ t.regs 13 = r 13 ∧ t.regs 7 = r 13 ∧ t.regs 6 = word n ∧
      (¬isNone method.toUInt32 → t.regs 12 = word n)) := by
  dsimp only [Legacy.outputCount, outputResume]
  obtain ⟨none, single⟩ := outputModes method
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at none single
  x86_block code
  simp (config := { decide := true }) only [top, zeroAdd, mode,
    show ((2 : Word).truncate 32).zeroExtend 64 = 2 from rfl, none]
  refine ⟨read, ?_⟩
  by_cases no : isNone method.toUInt32
  · simp only [ite_eq_left no, show (!isNone method.toUInt32) = false by rw [no]; rfl,
      Bool.false_eq_true, ↓reduceIte]
    x86_block code
    simp only [top]
    exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, arg, rfl, rfl, rfl,
      fun conflict => (conflict no).elim⟩
  simp only [ite_eq_right no,
    show (!isNone method.toUInt32) = true by rw [Bool.eq_false_iff.mpr no]; rfl, ↓reduceIte]
  x86_block code
  simp (config := { decide := true }) only [top, zeroAdd, mode,
    show ((3 : Word).truncate 32).zeroExtend 64 = 3 from rfl, single]
  refine ⟨read, ?_⟩
  by_cases one : isSingle method.toUInt32
  · simp only [one, ↓reduceIte]
    x86_block code
    have fit : i + 1 ≤ 2 ^ 17 := by
      have : ¬body.outputs.val.length ≤ i := fun late => regular ⟨one, late⟩
      omega
    simp only [top, zeroAdd, index, singleCount fit]
    refine ⟨chosen, ?_⟩
    x86_block code
    simp only [top, lowCount fit]
    exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, arg, rfl, rfl, rfl, fun _ => rfl⟩
  simp only [Bool.eq_false_iff.mpr one, Bool.false_eq_true, ↓reduceIte]
  x86_block code
  simp only [arg, top, zeroAdd]
  refine ⟨Spend.xSlot header (by decide), Spend.xSlot header (by decide), link, user, _,
    .refl, rfl, rfl, rfl, rfl, arg, rfl, rfl, ?_, fun _ => lowOutputCount gap small⟩
  exact (congrArg (fun x : Word => (x.truncate 32).zeroExtend 64)
    (lowOutputCount gap small)).trans (lowCount small)

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
