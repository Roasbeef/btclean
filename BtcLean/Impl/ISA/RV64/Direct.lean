import BtcLean.Impl.ISA.RV64.Lookup
import BtcLean.Impl.ISA.Direct

/-!
  # The RV64 direct-push bounds check

  The opcode fixes the payload length. The machine compares the total
  width with the bytes remaining from the cursor, including the opcode.

  Checked claims:
  * From the width branch, each direct push reaches the cursor write
    exactly when its payload fits. Otherwise it reaches the error path.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The signed length test distinguishes the cursor write from the malformed
push path. The receiver spill is the only write between these two branches. -/
def AtDirect (r : Nat → Word) (m : Memory) (data : Word) (pos size cap : Nat)
    (op : UInt8) (t : State) : Prop :=
  t.pc = (if op.toNat ≤ size - (pos + 1) then btcdRV64NextBase + 236 else
    btcdRV64NextBase + 350) ∧
  t.mem = store64 m (r 2 + 112) (r 10) ∧
  t.regs 5 = record btcdRV64OpcodesBase op ∧ t.regs 6 = word pos ∧
  t.regs 7 = word (size - pos) ∧ t.regs 18 = data + word pos ∧
  t.regs 19 = word (op.toNat + 1) ∧ t.regs 20 = word (cap - pos) ∧
  t.regs 2 = r 2 ∧ t.regs 10 = r 10 ∧ t.regs 27 = r 27

/-- The linked bounds check admits exactly the direct pushes with a complete
payload. It computes the base, remaining length and capacity of the slice. -/
theorem direct_bounds {r : Nat → Word} {m : Memory} {data : Word} {pos size : Nat}
    {op : UInt8} {s : State} (atWidth : AtWidth r m data pos size op s)
    (lo : 1 ≤ op.toNat) (small : op.toNat ≤ 75)
    (lt : pos < size) (cap : Nat) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (capacity : readLE m (r 10 + 16) 8 = word cap)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (code : Apart (r 2 + 112) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (r 2 + 112) (r 10) 88) :
    Arrives s (AtDirect r m data pos size cap op) := by
  obtain ⟨pc, cur, heap⟩ := s
  obtain ⟨whereAt, mem, ptr, index, len, idx, base, width, sp, tok, g⟩ := atWidth
  change pc = _ at whereAt
  change heap = _ at mem
  have posWidth := direct_positive lo small
  have ne : OpcodeTable.width op ≠ 1 := by
    intro one
    rw [one] at posWidth
    exact (by decide : ¬1 < (1 : Word).toInt) posWidth
  rw [ite_eq_right ne] at whereAt
  subst pc heap
  dsimp only at ptr index len idx base width sp tok g
  have saved : Text.Mapped btcdRV64NextBase btcdRV64Next (store64 m (r 2 + 112) (r 10)) :=
    mapped.afterStore 8 (r 10) code
  have field := read_after_spill m _ (r 10 + 16) (r 10) 8 (obj.field 16 8 (by decide))
  rv_block mapped
  rw [sp, tok]
  rv_block saved
  change (1 : Word).toInt < (OpcodeTable.width op).toInt at posWidth
  rw [tok, field, capacity, width, ite_eq_right (fun h => Int.not_le.mpr posWidth
    (of_decide_eq_true h))]
  rv_block saved
  rw [idx, len, base, width, direct_width small, slice_mask (by omega : pos < cap) bound,
    word_sub (by omega : pos ≤ cap), word_sub (by omega : pos ≤ size)]
  rw [word_signed (by omega : size - pos < 2 ^ 63),
    word_signed (by omega : op.toNat + 1 < 2 ^ 63)]
  refine ⟨_, .refl, ?_, rfl, ptr, index, rfl, rfl, width.trans (direct_width small),
    rfl, sp, tok, g⟩
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  by_cases full : op.toNat ≤ size - (pos + 1)
  · rw [ite_eq_left full, ite_eq_right (by omega : ¬size - pos < op.toNat + 1)]
    rfl
  · rw [ite_eq_right full, ite_eq_left (by omega : size - pos < op.toNat + 1)]
    rfl

end BtcLean.Impl.ISA.RV64.Next
