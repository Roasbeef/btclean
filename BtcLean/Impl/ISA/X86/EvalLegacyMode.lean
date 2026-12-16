import BtcLean.Impl.ISA.X86.EvalLegacyLocals
import BtcLean.Script.Sighash.Common

/-!
  # The legacy mode test in x86-64 SignatureHash

  The checker passed the full method byte. The routine reloads the
  complete saved value before masking it into a separate local slot.

  Checked claims:
  * Only SINGLE falls through to the output-count comparison.
  * The masked value occupies a separate four-byte local slot.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- The five-bit base type represented as a zero-extended register. -/
def baseType (method : UInt8) : Word :=
  (Script.Sighash.baseType method.toUInt32).toBitVec.zeroExtend 64

private theorem masked (method : UInt8) :
    resize false (method.toBitVec.zeroExtend 64 &&& 31) = baseType method ∧
    (resize false (baseType method) == 3) = Script.Sighash.isSingle method.toUInt32 := by
  simp only [Script.Sighash.isSingle, Script.Sighash.baseType, baseType, resize]
  bv_decide

/-- The stored hash type is masked into its own slot and the linked
branch selects the output count only for SINGLE. -/
theorem mode {method : UInt8} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (write : UserSpan p.writable (sp + 68) 4)
    (read : UserSpan p.readable (sp + 44) 4)
    (kind : resize false (readLE m (sp + 44) 4) = method.toBitVec.zeroExtend 64) :
    CheckedArrives p ⟨base + 120, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if Script.Sighash.isSingle method.toUInt32 then 136 else 171) ∧
      t.fsBase = fs ∧
      t.mem = storeLE 4 m (sp + 68) (baseType method) ∧
      t.regs 4 = sp ∧ t.regs 15 = r 15 ∧ t.regs 14 = r 14 ∧ t.regs 3 = r 3 ∧
      t.regs 9 = r 9) := by
  x86_block code
  simp only [zeroAdd, top]
  refine ⟨read, write, ?_⟩
  obtain ⟨mask, single⟩ := masked method
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at kind mask
  rw [kind, mask]
  have saved := code.afterStore 4 (baseType method)
    (Payload.textAway write ex)
  x86_block saved
  have test : (! (resize false (baseType method) == 3)) = true ↔
      Script.Sighash.isSingle method.toUInt32 ≠ true := by
    rw [single]
    simp
  by_cases yes : Script.Sighash.isSingle method.toUInt32 = true
  · erw [ite_eq_right (mt test.mp (not_not.mpr yes))]
    simp only [ite_eq_left yes]
    exact ⟨(ex.2 136 (by decide +kernel)).1, _, .refl,
      rfl, rfl, rfl, top, rfl, rfl, rfl, rfl⟩
  erw [ite_eq_left (test.mpr yes)]
  simp only [ite_eq_right yes]
  exact ⟨(ex.2 171 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, top, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
