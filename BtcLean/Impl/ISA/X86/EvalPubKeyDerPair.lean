import BtcLean.Impl.ISA.X86.EvalPubKeyCompact

/-!
  # Reading a pair of short-form DER integers on x86-64

  The compact initializer preserves the input pointer and length.
  The next instructions read the signed example's 70-byte prefix.

  Checked claims:
  * The sequence and integer lengths select the two 32-byte fields.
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

/-- The checked sequence and first INTEGER header leave a 32-byte
count and an offset of four bytes into the original signature. -/
theorem readSequence (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (len : r 3 = 70) (src : r 5 = data) (read : UserSpan p.readable data 70)
    (tag : readLE m data 1 = 48)
    (body : readLE m (data + 1) 1 = 68)
    (first : readLE m (data + 2) 1 = 2) (rlen : readLE m (data + 3) 1 = 32) :
    CheckedArrives p ⟨base + 83, r, f, m, fs⟩ (fun t =>
      t.pc = base + 183 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = 0 ∧ t.regs 1 = 4 ∧ t.regs 2 = 32 ∧ t.regs 3 = 70 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [len]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [src, zeroAdd, addZero]
  refine ⟨by simpa using read.field 0 1 (by decide), ?_⟩
  rw [tag, ite_eq_right (by decide)]
  x86_block code
  simp only [len]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [body]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [len, BitVec.reduceAdd]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [first, ite_eq_right (by decide)]
  x86_block code
  simp only [len, BitVec.reduceAdd, zeroAdd]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [src, BitVec.reduceAdd, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [rlen, ite_eq_right (by decide)]
  exact ⟨(ex.2 183 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rfl, rfl, rfl, len, rfl, src, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
