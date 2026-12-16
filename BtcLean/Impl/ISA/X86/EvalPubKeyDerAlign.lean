import BtcLean.Impl.ISA.X86.EvalPubKeyCompact

/-!
  # Copying the aligned middle of the second DER integer on x86-64

  The parser has already written the outer words to the compact buffer.

  Checked claims:
  * The aligned middle loop will copy three 8-byte words.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data : Word}

/-- Aligning the destination leaves a 24-byte range starting at offset eight. -/
theorem alignSecond (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 7 = data)
    (count : r 6 = 32) (dst : r 2 = sp)
    (aligned : (sp + 8) &&& (-8) = sp + 8) :
    CheckedArrives p ⟨base + 962, r, f, m, fs⟩ (fun t =>
      t.pc = base + 996 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = 24 ∧ t.regs 1 = r 1 ∧ t.regs 2 = 0 ∧ t.regs 3 = r 3 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 7 = data + 8 ∧
      t.regs 8 = sp + 8 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [src, count, dst, BitVec.reduceAdd, zeroAdd, addZero]
  erw [aligned, show sp - (sp + 8) = -8 by rw [← BitVec.sub_sub]; simp]
  rw [ite_eq_right (by decide)]
  x86_block code 996
  rw [show data - -8 = data + 8 by simp [BitVec.sub_eq_add_neg]]
  exact ⟨(ex.2 996 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, count, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
