import BtcLean.Impl.ISA.X86.EvalPubKeyDerCopy

/-!
  # Copying the second 32-byte DER integer on x86-64

  The first copy writes the high half of the local compact buffer.
  Its source begins 38 bytes into the submitted DER signature.

  Checked claims:
  * The measured copy uses the second integer in the live signature.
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

/-- The aligned compact buffer receives the outer words of the second integer. -/
theorem copySecond (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data 70)
    (start : r 7 = 38) (count : r 6 = 32)
    (dst : r 13 = sp) (write : UserSpan p.writable sp 64) :
    CheckedArrives p ⟨base + 800, r, f, m, fs⟩ (fun t =>
      t.pc = base + 962 ∧ t.mem = ends m (data + 38) (data + 62) (sp + 32) ∧ t.fsBase = fs ∧
      t.regs 0 = 32 ∧ t.regs 1 = r 1 ∧ t.regs 2 = sp + 32 ∧ t.regs 3 = r 3 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 6 = 32 ∧ t.regs 7 = data + 38 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  x86_block code
  simp only [start, count, src, dst, BitVec.reduceAdd, zeroAdd]
  rw [ite_eq_left (by decide)]
  x86_block code
  simp only [BitVec.reduceAdd, zeroAdd, addZero, BitVec.add_comm (38 : Word) data,
    show sp - 32 + 64 = sp + 32#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  have safe := Payload.textAway write ex
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have a := code.afterStore 8 (readLE m (data + 38) 8) (safe.storeField 32 8 (by decide))
  x86_block a
  simp only [zeroAdd, count, BitVec.reduceAdd,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 (32 : Word)) + -8 = 24#64 by decide]
  have nested : sp + 56#64 = sp + 32 + 24 := by rw [BitVec.add_assoc]; rfl
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  rw [nested]
  exact ⟨(ex.2 962 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, src, count, rfl, rfl, dst, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
