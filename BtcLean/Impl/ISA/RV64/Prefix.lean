import BtcLean.Impl.ISA.RV64.Lookup
import BtcLean.Impl.ISA.Prefix

/-!
  # The RV64 PUSHDATA length check

  Before loading a length, Next compares the bytes following the opcode
  with the width supplied by the linked opcode record.

  Checked claims:
  * Each PUSHDATA reaches the field loads or the truncated-header
    branch according to the number of remaining bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- An incomplete length field reaches the short-header error before any
field load. Otherwise the target address is the first field byte. -/
def AtPrefix (r : Nat → Word) (m : Memory) (data : Word) (pos size cap k : Nat)
    (op : UInt8) (t : State) : Prop :=
  t.pc = (if k ≤ size - (pos + 1) then btcdRV64NextBase + 520 else btcdRV64NextBase + 988) ∧
  t.mem = store64 m (r 2 + 112) (r 10) ∧ t.regs 5 = record btcdRV64OpcodesBase op ∧
  t.regs 6 = word pos ∧ t.regs 7 = word (size - pos) ∧
  t.regs 9 = data + (if cap - (pos + 1) = 0 then 0 else word (pos + 1)) ∧
  t.regs 18 = word (size - (pos + 1)) ∧ t.regs 19 = -word k ∧
  t.regs 20 = word (cap - pos) ∧ t.regs 21 = word (cap - (pos + 1)) ∧ t.regs 22 = word k ∧
  t.regs 2 = r 2 ∧ t.regs 10 = r 10 ∧ t.regs 27 = r 27

/-- The width branch tests that the entire PUSHDATA field fits before
reading its length. The only write is the receiver spill. -/
theorem prefix_bounds {r : Nat → Word} {m : Memory} {data : Word} {pos size k : Nat}
    {op : UInt8} {s : State} (atWidth : AtWidth r m data pos size op s)
    (p : Prefix op k) (lt : pos < size) (cap : Nat) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (capacity : readLE m (r 10 + 16) 8 = word cap)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (code : Apart (r 2 + 112) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (r 2 + 112) (r 10) 88) :
    Arrives s (AtPrefix r m data pos size cap k op) := by
  obtain ⟨pc, cur, heap⟩ := s
  obtain ⟨whereAt, mem, ptr, index, len, idx, base, width, sp, tok, g⟩ := atWidth
  change pc = _ at whereAt
  change heap = _ at mem
  have neg := p.negative
  have ne : OpcodeTable.width op ≠ 1 := by
    rw [p.width.1]
    intro eq
    rw [eq] at neg
    exact (by decide : ¬(1 : Word).toInt < 0) neg
  rw [ite_eq_right ne] at whereAt
  subst pc heap
  dsimp only at ptr index len idx base width sp tok g
  have saved : Text.Mapped btcdRV64NextBase btcdRV64Next (store64 m (r 2 + 112) (r 10)) :=
    mapped.afterStore 8 (r 10) code
  have field := read_after_spill m _ (r 10 + 16) (r 10) 8 (obj.field 16 8 (by decide))
  rv_block mapped
  rw [sp, tok]
  rv_block saved
  have h : (-word k).toInt ≤ (1 : Word).toInt := Int.le_trans (Int.le_of_lt neg) (by decide)
  rw [tok, field, capacity, width, p.width.1, ite_eq_left (decide_eq_true h)]
  rv_block saved
  have skip : ¬(0 : Word).toInt ≤ (-word k).toInt := Int.not_le.mpr neg
  rw [width, p.width.1, ite_eq_right (fun e => skip (of_decide_eq_true e))]
  rv_block saved
  rw [idx, len, width, p.width.1, base, word_sub (by omega : pos ≤ cap),
    word_sub (by omega : pos ≤ size), remainder lt, remainder (by omega : pos < cap)]
  have sub (v : Word) : 0 - v = -v := BitVec.zero_sub v
  have step : BitVec.ofNat 64 pos + 1 = word (pos + 1) := BitVec.ofNat_add_ofNat pos 1
  have max := p.width.2.2.2.2
  simp only [sub, BitVec.neg_neg, step,
    guarded_offset _ (by omega : cap - (pos + 1) < 2 ^ 63)]
  rw [word_signed (by omega : size - (pos + 1) < 2 ^ 63), word_signed (by omega : k < 2 ^ 63)]
  refine ⟨_, .refl, ?_, rfl, ptr, index, rfl, ?_, rfl, width.trans p.width.1, rfl,
    rfl, rfl, sp, tok, g⟩
  · simp only [decide_eq_true_eq, Int.ofNat_lt]
    by_cases full : k ≤ size - (pos + 1)
    · rw [ite_eq_left full, ite_eq_right (Nat.not_lt.mpr full)]
      rfl
    · rw [ite_eq_right full, ite_eq_left (Nat.lt_of_not_ge full)]
      rfl
  · exact BitVec.add_comm _ _

end BtcLean.Impl.ISA.RV64.Next
