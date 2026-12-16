import BtcLean.Impl.ISA.X86.EvalPubKeyTinyCopy
import BtcLean.Impl.ISA.Core.SecpStrictFields

/-!
  # The zero-length DER copy

  The low three bits of the length are all zero. The final TEST
  branches past the single-byte store and leaves the slot intact.

  Checked claims:
  * Both copy sites return the initialized 32-byte zero field.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Impl.ISA.Scan (Framed)
set_option maxRecDepth 65536

/-- Neither site reads or writes a payload when the scan exhausted
the INTEGER. The previously cleared slot already holds its value. -/
theorem emptySlot {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
    {base sp fs data : Word} {first : Bool}
    (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (count : r (scanCount first) = 0) (dst : r 13 = sp)
    (zero : FieldAt m (slotBase first sp) (List.replicate 32 0)) :
    CheckedArrives p ⟨base + copySite first, r, f, m, fs⟩ (fun t =>
      t.pc = base + slotEnd first ∧ t.fsBase = fs ∧
      Framed m t.mem (slotBase first sp) 32 ∧ FieldAt t.mem (slotBase first sp) (compactField []) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 12 = r 12 ∧
      t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      (if first then t.regs 6 = r 6 ∧ t.regs 7 = r 7 else t.regs 1 = r 1)) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  cases first <;>
    simp only [copySite, scanCount, slotEnd, Bool.false_eq_true, ↓reduceIte] at * <;>
    x86_block code
  all_goals
    simp only [count, zeroAdd, BitVec.reduceAdd]
    rw [ite_eq_right (by decide)]
    x86_block code
    simp only [count, BitVec.reduceAdd]
    rw [ite_eq_right (by decide)]
    x86_block code
  · exact ⟨(ex.2 848 (by decide +kernel)).1, _, .refl, rfl, rfl, fun _ _ _ => rfl, zero,
      rfl, src, rfl, dst, rfl, rfl, rfl⟩
  exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, fun _ _ _ => rfl, zero,
    rfl, src, rfl, dst, rfl, rfl, And.intro rfl rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
