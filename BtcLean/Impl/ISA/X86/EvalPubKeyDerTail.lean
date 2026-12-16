import BtcLean.Impl.ISA.X86.EvalPubKeyDerKeep

/-!
  # The second integer after the x86-64 DER parser's first copy

  The first copy returns to the second integer, whose original
  start and count have remained in registers.

  Checked claims:
  * The measured path tests the leading byte at offset 38.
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

/-- A nonzero leading byte keeps the second source range intact. -/
theorem keepSecond (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data 70)
    (start : r 7 = 38) (count : r 6 = 32) (head : m (data + 38) ≠ 0) :
    CheckedArrives p ⟨base + 939, r, f, m, fs⟩ (fun t =>
      t.pc = base + 800 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = put r 1 0) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  x86_block code
  simp only [count, BitVec.reduceAdd]
  rw [ite_eq_left (by decide)]
  x86_block code
  simp only [start, src, BitVec.reduceAdd, zeroAdd, addZero]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  erw [Btcd.RiscV.readByte, ite_eq_right (nonzeroHead head)]
  x86_block code
  simp only [count, BitVec.reduceAdd]
  rw [ite_eq_left (by decide)]
  exact ⟨(ex.2 800 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
