import BtcLean.Impl.ISA.X86.EvalPubKeyCompact

/-!
  # Bounding the second DER integer on x86-64

  The parser uses the length of the first integer to find the
  second INTEGER header at byte 36 of the signature.

  Checked claims:
  * Both lengths fit the original 70-byte input.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word}

/-- Reading the second INTEGER header finds the next 32-byte field. -/
theorem readSecond (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = 70) (src : r 5 = data) (read : UserSpan p.readable data 70)
    (start : r 1 = 4) (count : r 2 = 32)
    (second : readLE m (data + 36) 1 = 2) (slen : readLE m (data + 37) 1 = 32) :
    CheckedArrives p ⟨base + 183, r, f, m, fs⟩ (fun t =>
      t.pc = base + 271 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = 0 ∧ t.regs 1 = 4 ∧ t.regs 2 = 32 ∧ t.regs 3 = 32 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 6 = 32 ∧ t.regs 7 = 38 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [len, start, count, BitVec.reduceAdd]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [len, start, count, BitVec.reduceAdd, zeroAdd, addZero]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [second, ite_eq_right (by decide)]
  x86_block code
  simp only [len, BitVec.reduceAdd, zeroAdd]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [slen, ite_eq_right (by decide)]
  x86_block code
  simp only [len, BitVec.reduceAdd]
  rw [ite_eq_right (by decide)]
  exact ⟨(ex.2 271 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rfl, start, count, rfl, rfl, src, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
