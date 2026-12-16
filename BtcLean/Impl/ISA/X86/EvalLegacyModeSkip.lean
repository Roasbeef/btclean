import BtcLean.Impl.ISA.X86.EvalLegacyInputSkip
import BtcLean.Impl.ISA.X86.EvalLegacyModeSetup

/-!
  # Dispatch after the empty script

  A zero size keeps the temporary inline and skips the data call.
  The saved mode selects the original sequence or the zero store.

  Checked claims:
  * The saved word clears a sequence exactly for NONE and SINGLE.
  * Both destinations retain the current cursor and receiver.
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

/-- NONE and SINGLE clear every nonselected input sequence. -/
def clearSequence (method : UInt8) : Bool :=
  Script.Sighash.isNone method.toUInt32 || Script.Sighash.isSingle method.toUInt32

/-- The unsigned comparison with one identifies exactly the two
clearing modes after the 32-bit subtraction. -/
theorem clearSequence_eq (method : UInt8) :
    let x := (modeWord method).truncate 32 |>.zeroExtend 64
    (decide (x.toNat < 1) || x == 1) = clearSequence method := by
  let x := (modeWord method).truncate 32 |>.zeroExtend 64
  change (decide (x < 1) || x == 1) = clearSequence method
  simp only [x, modeWord, baseType, resize, clearSequence, Script.Sighash.isNone,
    Script.Sighash.isSingle, Script.Sighash.baseType, Bool.false_eq_true, ↓reduceIte,
    UInt32.toBitVec_and, UInt8.toBitVec_toUInt32]
  bv_decide

/-- The empty script and mode test reach the zero local store at
+798 or the original sequence load at +903. -/
theorem skipArm {method : UInt8} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (len : readLE m (sp + 540) 4 = 0)
    (all : (readLE m (sp + 40) 4).truncate 32 = (modeWord method).truncate 32)
    (read : UserSpan p.readable sp 544) :
    CheckedArrives p ⟨base + 750, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if clearSequence method then 798 else 903) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 4 = sp ∧
      t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧ t.regs 13 = r 13) := by
  x86_block code
  simp only [top, zeroAdd, len]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  split
  case isFalse tiny => exact (tiny (by decide)).elim
  x86_block code
  x86_block code
  simp only [top, zeroAdd, all]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  change CheckedArrives p
    ⟨if (! (decide (((modeWord method).truncate 32 |>.zeroExtend 64).toNat < 1) ||
      ((modeWord method).truncate 32 |>.zeroExtend 64) == 1)) then base + 903 else base + 798,
      _, _, _, _⟩ _
  rw [clearSequence_eq]
  cases clearSequence method
  · exact ⟨(ex.2 903 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, rfl, rfl, rfl, rfl⟩
  exact ⟨(ex.2 798 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
