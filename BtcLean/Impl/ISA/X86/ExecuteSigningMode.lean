import BtcLean.Impl.ISA.X86.ExecuteSigningSpill
import BtcLean.Script.Sighash.Legacy

/-!
  # The base hash mode in calcSignatureHash

  Checked claims:
  * The 32-bit mask and branch use precisely the five low bits of the supplied method.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The 32-bit mask is applied to the original hash-type argument. -/
def signingMode (method : Word) : Word := resize false (method &&& 31)

/-- The conditional branch tests exactly the legacy SINGLE mode. -/
theorem signingSingle (method : UInt8) :
    (resize false (signingMode (method.toBitVec.zeroExtend 64)) == 3) =
      Script.Sighash.isSingle method.toUInt32 := by
  simp only [Script.Sighash.isSingle, Script.Sighash.baseType, signingMode, resize]
  bv_decide

/-- The checked mask and its spill leave the full type undisturbed
in the argument area. Only SINGLE executes the count comparison. -/
theorem signingTest {method : UInt8}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (write : UserSpan p.writable sp 304) (top : r 4 = sp + 8)
    (kind : r 7 = method.toBitVec.zeroExtend 64) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 57, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase +
        (if Script.Sighash.isSingle method.toUInt32 then 69 else 107) ∧
      t.mem = storeLE 4 m (sp + 52) (signingMode (r 7)) ∧
      t.regs = put r 7 (signingMode (r 7)) ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have next := mapped.afterStore 4 (signingMode (r 7)) (safe.storeField 52 4 (by decide))
  x86_block next
  have test : (! (resize false (signingMode (r 7)) == 3)) = true ↔
      Script.Sighash.isSingle method.toUInt32 ≠ true := by
    rw [kind, signingSingle]; simp
  by_cases yes : Script.Sighash.isSingle method.toUInt32 = true
  · erw [ite_eq_right (mt test.mp (not_not.mpr yes))]
    simp only [ite_eq_left yes]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  erw [ite_eq_left (test.mpr yes)]
  simp only [ite_eq_right yes]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
