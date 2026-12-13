import BtcLean.Impl.ISA.X86.Lookup
import BtcLean.Impl.ISA.Direct

/-!
  # The x86-64 direct-push bounds check

  The opcode fixes the payload length. The machine compares the total
  width with the bytes remaining from the cursor, including the opcode.

  Checked claims:
  * From the width branch, each direct push reaches the cursor write
    exactly when its payload fits. Otherwise it reaches the error path.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.OpcodeTable (width)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- On a direct push the linked branch selects the cursor write if the
payload fits. Otherwise it selects construction of the malformed-push error. -/
def AtDirect (r : Nat → Word) (m : Memory) (fs data : Word) (pos size cap : Nat)
    (op : UInt8) (t : State) : Prop :=
  t.pc = (if op.toNat ≤ size - (pos + 1) then btcdAMD64NextBase + 211 else
    btcdAMD64NextBase + 338) ∧
  t.mem = store64 m (r 4 + 120) (r 0) ∧ t.fsBase = fs ∧
  t.regs 7 = record btcdAMD64OpcodesBase op ∧ t.regs 8 = word pos ∧
  t.regs 9 = word (cap - pos) ∧ t.regs 12 = word (size - pos) ∧
  t.regs 13 = ((word pos).truncate 32).zeroExtend 64 ∧ t.regs 1 = data ∧
  t.regs 6 = word (op.toNat + 1) ∧ t.regs 2 = btcdAMD64OpcodesBase ∧
  t.regs 3 = op.toBitVec.zeroExtend 64 * 32 ∧
  t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 0 = r 0 ∧ t.regs 14 = r 14 ∧
  t.regs 46 = r 46 ∧ t.regs 47 = r 47

/-- The original width comparison bypasses the length-prefixed cases.
The remaining signed check admits exactly the complete direct pushes. -/
theorem direct_bounds {r : Nat → Word} {m : Memory} {fs data : Word} {pos size : Nat}
    {op : UInt8} {s : State} (atWidth : AtWidth r m fs data pos size op s)
    (lo : 1 ≤ op.toNat) (small : op.toNat ≤ 75)
    (lt : pos < size) (cap : Nat) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (capacity : readLE m (r 0 + 16) 8 = word cap)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (code : Apart (r 4 + 120) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 + 120) (r 0) 88) :
    Arrives s (AtDirect r m fs data pos size cap op) := by
  obtain ⟨pc, cur, flags, heap, fs'⟩ := s
  obtain ⟨whereAt, mem, seg, ptr, index, len, low, base, wd, sp, bp, tok, g, lo', hi',
    cmp, table, scale⟩ := atWidth
  change pc = _ at whereAt
  change heap = _ at mem
  change fs' = _ at seg
  change flags = _ at cmp
  have posWidth := direct_positive lo small
  have ne : width op ≠ 1 := by
    intro one
    rw [one] at posWidth
    exact (by decide : ¬1 < (1 : Word).toInt) posWidth
  rw [ite_eq_right ne] at whereAt
  subst pc heap fs' flags
  dsimp only at ptr index len low base wd sp bp tok g lo' hi' table scale
  have saved : Mapped btcdAMD64NextBase btcdAMD64Next (store64 m (r 4 + 120) (r 0)) :=
    mapped.afterStore 8 (r 0) code
  have field := read_after_spill m _ (r 0 + 16) (r 0) 8 (obj.field 16 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, sp, tok]
  x86_block saved
  change (1 : Word).toInt < (width op).toInt at posWidth
  simp only [zeroAdd, tok, field, capacity, ite_eq_right
    (fun h => Int.not_le.mpr posWidth (of_decide_eq_true h))]
  x86_block saved
  rw [index, len, wd, direct_width small]
  have mask : (-(word cap - word pos)).sshiftRight 63 &&& word pos = word pos := by
    rw [BitVec.and_comm, BitVec.neg_sub, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
    exact slice_mask (by omega) bound
  rw [mask, word_sub (by omega : pos ≤ cap), word_sub (by omega : pos ≤ size)]
  rw [word_signed (by omega : size - pos < 2 ^ 63),
    word_signed (by omega : op.toNat + 1 < 2 ^ 63)]
  refine ⟨_, .refl, ?_, rfl, rfl, ptr, rfl, rfl, rfl, low, base, wd.trans (direct_width small),
    table, scale, sp, bp, tok, g, lo', hi'⟩
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  by_cases full : op.toNat ≤ size - (pos + 1)
  · rw [ite_eq_left full, ite_eq_right (by omega : ¬size - pos < op.toNat + 1)]
    rfl
  · rw [ite_eq_right full, ite_eq_left (by omega : size - pos < op.toNat + 1)]
    rfl

end BtcLean.Impl.ISA.X86.Next
