import BtcLean.Impl.ISA.X86.EvalPubKeyCompact

/-!
  # Copying the first 32-byte DER integer on x86-64

  The first copy writes the low half of the local compact buffer.
  Its source begins four bytes into the submitted DER signature.

  Checked claims:
  * The measured copy uses the first integer in the live signature.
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

/-- The two initial stores write the outer words before the aligned copy. -/
def ends (m : Memory) (first last dst : Word) : Memory :=
  let low := storeLE 8 m dst (readLE m first 8)
  storeLE 8 low (dst + 24) (readLE low last 8)

/-- The aligned compact buffer receives the outer words of the first integer. -/
theorem copyFirst (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data 70)
    (start : r 1 = 4) (count : r 2 = 32)
    (dst : r 13 = sp) (write : UserSpan p.writable sp 64) :
    CheckedArrives p ⟨base + 699, r, f, m, fs⟩ (fun t =>
      t.pc = base + 886 ∧ t.mem = ends m (data + 4) (data + 28) sp ∧ t.fsBase = fs ∧
      t.regs 0 = 32 ∧ t.regs 1 = data + 4 ∧ t.regs 2 = 32 ∧ t.regs 3 = r 3 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 8 = sp ∧
      t.regs 12 = r 12 ∧ t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [start, count, src, dst, BitVec.reduceAdd, zeroAdd]
  rw [ite_eq_left (by decide)]
  x86_block code
  simp only [BitVec.reduceAdd, zeroAdd, addZero, BitVec.add_comm (4 : Word) data,
    BitVec.sub_add_cancel]
  have safe := Payload.textAway write ex
  refine ⟨Spend.xSlot read (by decide), by simpa using write.field 0 8 (by decide), ?_⟩
  have a := code.afterStore 8 (readLE m (data + 4) 8) (safe.storeField 0 8 (by decide))
  rw [BitVec.add_zero] at a
  x86_block a
  simp only [zeroAdd, count, BitVec.reduceAdd,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 (32 : Word)) + -8 = 24#64 by decide]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide),
    (ex.2 886 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
    rfl, count, rfl, rfl, src, rfl, rfl, rfl, rfl, dst, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
