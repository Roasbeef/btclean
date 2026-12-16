import BtcLean.Impl.ISA.X86.EvalPubKeyCompact

/-!
  # The x86-64 DER parser keeps the first 32-byte integer

  A nonzero leading byte keeps the entire first integer. The count
  falls within the parser's 32-byte bound.

  Checked claims:
  * The first copy sees the original source, offset and count.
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

/-- Shifting a nonzero byte into the high eight bits keeps it unequal to zero. -/
theorem nonzeroHead : ∀ {b : BitVec 8}, b ≠ 0 →
    ¬(b.zeroExtend 64 <<< 56 == BitVec.zeroExtend 64 (0#8) <<< 56) = true := by
  decide +kernel

/-- A nonzero leading byte keeps the first source range intact. -/
theorem keepFirst (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data 70)
    (start : r 1 = 4) (count : r 2 = 32) (head : m (data + 4) ≠ 0) :
    CheckedArrives p ⟨base + 271, r, f, m, fs⟩ (fun t =>
      t.pc = base + 699 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = r) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [count, BitVec.reduceAdd]
  rw [ite_eq_left (by decide)]
  x86_block code
  simp only [start, src, BitVec.reduceAdd, zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [Btcd.RiscV.readByte]
  erw [ite_eq_right (nonzeroHead head)]
  x86_block code
  simp only [count, BitVec.reduceAdd]
  rw [ite_eq_left (by decide)]
  exact ⟨(ex.2 699 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
