import BtcLean.Impl.ISA.X86.Lookup
import BtcLean.Impl.ISA.Prefix

/-!
  # The x86-64 PUSHDATA length check

  Before loading a length, Next compares the bytes following the opcode
  with the width supplied by the linked opcode record.

  Checked claims:
  * Each PUSHDATA reaches the field loads or the truncated-header
    branch according to the number of remaining bytes.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart read_after_spill)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.OpcodeTable (width)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- The header-size test precedes every dynamic data length load.
The stack holds both the receiver and the selected opcode record. -/
def AtPrefix (r : Nat → Word) (m : Memory) (fs data : Word) (pos size cap k : Nat)
    (op : UInt8) (t : State) : Prop :=
  let bytes := store64 m (r 4 + 120) (r 0)
  let start := if cap - (pos + 1) = 0 then 0 else word (pos + 1)
  t.pc = (if k ≤ size - (pos + 1) then btcdAMD64NextBase + 553 else btcdAMD64NextBase + 1055) ∧
  t.mem = store64 bytes (r 4 + 72) (record btcdAMD64OpcodesBase op) ∧ t.fsBase = fs ∧
  t.regs 6 = word k ∧ t.regs 7 = data + start ∧ t.regs 8 = word (cap - pos) ∧
  t.regs 9 = -word k ∧ t.regs 10 = word (size - (pos + 1)) ∧
  t.regs 11 = word (cap - (pos + 1)) ∧ t.regs 12 = word (size - pos) ∧
  t.regs 13 = ((word pos).truncate 32).zeroExtend 64 ∧ t.regs 15 = start ∧
  t.regs 1 = data ∧ t.regs 2 = btcdAMD64OpcodesBase ∧ t.regs 3 = op.toBitVec.zeroExtend 64 * 32 ∧
  t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 0 = r 0 ∧ t.regs 14 = r 14 ∧
  t.regs 46 = r 46 ∧ t.regs 47 = r 47

/-- The PUSHDATA cases select the short-header path exactly when the
script has too few bytes to read the embedded length. -/
theorem prefix_bounds {r : Nat → Word} {m : Memory} {fs data : Word} {pos size k : Nat}
    {op : UInt8} {s : State} (atWidth : AtWidth r m fs data pos size op s)
    (p : Prefix op k)
    (lt : pos < size) (cap : Nat) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (capacity : readLE m (r 0 + 16) 8 = word cap)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (code : Apart (r 4 + 120) btcdAMD64NextBase btcdAMD64Next.size)
    (code' : Apart (r 4 + 72) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 + 120) (r 0) 88) :
    Arrives s (AtPrefix r m fs data pos size cap k op) := by
  obtain ⟨pc, cur, flags, heap, fs'⟩ := s
  obtain ⟨whereAt, mem, seg, ptr, index, len, low, base, wd, sp, bp, tok, g, lo', hi',
    cmp, table, scale⟩ := atWidth
  change pc = _ at whereAt
  change heap = _ at mem
  change fs' = _ at seg
  change flags = _ at cmp
  have neg := p.negative
  have ne : width op ≠ 1 := by
    rw [p.width.1]
    intro eq
    rw [eq] at neg
    exact (by decide : ¬(1 : Word).toInt < 0) neg
  rw [ite_eq_right ne] at whereAt
  subst pc heap fs' flags
  dsimp only at ptr index len low base wd sp bp tok g lo' hi' table scale
  have saved : Mapped btcdAMD64NextBase btcdAMD64Next (store64 m (r 4 + 120) (r 0)) :=
    mapped.afterStore 8 (r 0) code
  have field := read_after_spill m _ (r 0 + 16) (r 0) 8 (obj.field 16 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, sp, tok]
  x86_block saved
  have order : (-word k).toInt ≤ (1 : Word).toInt := Int.le_trans (Int.le_of_lt neg) (by decide)
  simp only [zeroAdd, tok, field, capacity, p.width.1, ite_eq_left (decide_eq_true order)]
  x86_block saved
  rw [wd, p.width.1, ite_eq_right (fun e => Int.not_le.mpr neg (of_decide_eq_true e))]
  x86_block saved
  simp only [zeroAdd, ptr, sp]
  have next : Mapped btcdAMD64NextBase btcdAMD64Next
      (store64 (store64 m (r 4 + 120) (r 0)) (r 4 + 72) (record btcdAMD64OpcodesBase op)) :=
    saved.afterStore 8 _ code'
  x86_block next
  simp only [zeroAdd, index, len, base, wd, p.width.1, BitVec.neg_neg]
  rw [word_sub (by omega : pos ≤ cap), word_sub (by omega : pos ≤ size),
    remainder lt, remainder (by omega : pos < cap)]
  have step : BitVec.ofNat 64 pos + 1 = word (pos + 1) := BitVec.ofNat_add_ofNat pos 1
  have max := p.width.2.2.2.2
  have addZero (w : Word) : w + 0 = w := BitVec.add_zero w
  simp only [step, guarded_offset _ (by omega : cap - (pos + 1) < 2 ^ 63), addZero]
  rw [word_signed (by omega : size - (pos + 1) < 2 ^ 63), word_signed (by omega : k < 2 ^ 63)]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, low, rfl, base,
    table, scale, sp, bp, tok, g, lo', hi'⟩
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  by_cases full : k ≤ size - (pos + 1)
  · rw [ite_eq_left full, ite_eq_right (Nat.not_lt.mpr full)]
    rfl
  · rw [ite_eq_right full, ite_eq_left (Nat.lt_of_not_ge full)]
    rfl

end BtcLean.Impl.ISA.X86.Next
