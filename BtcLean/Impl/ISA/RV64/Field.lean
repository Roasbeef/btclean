import BtcLean.Impl.ISA.Field
import BtcLean.Impl.ISA.RV64.Prefix

/-!
  # Loading the PUSHDATA length on RV64

  A complete header can still describe an invalid push. This stage
  shares the field loads between the two outcomes of the signed checks.

  Checked claims:
  * `load_length` decodes each field width, computes the remaining
    length and capacity, and selects the payload base.
  * `payload_bounds` takes the publication path iff the body fits.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem twoBytes (m : Memory) (a : Word) :
    ((readLE m a 1 ||| (readLE m (a + 1) 1 <<< 8)) <<< 48) >>> 48 = readLE m a 2 := by
  rw [readByte, readByte, readLE, readByte]
  change (((m a).zeroExtend 64 ||| ((m (a + 1)).zeroExtend 64 <<< 8)) <<< 48) >>> 48 =
    (m a).zeroExtend 64 ||| ((m (a + 1)).zeroExtend 64 <<< 8)
  bv_decide

private theorem fourBytes (m : Memory) (a : Word) :
    (readLE m (a + 3) 1 <<< 24) ||| ((readLE m (a + 2) 1 <<< 16) |||
      ((readLE m (a + 1) 1 <<< 8) ||| readLE m a 1)) = readLE m a 4 := by
  rw [readByte, readByte, readByte, readByte, readLE, readLE, readLE, readByte]
  rw [BitVec.or_comm, BitVec.or_comm ((m (a + 2)).zeroExtend 64 <<< 16),
    BitVec.or_comm ((m (a + 1)).zeroExtend 64 <<< 8)]
  rfl

private def Loaded (r : Nat → Word) (m : Memory) (k : Nat) (t : State) : Prop :=
  t.pc = btcdRV64NextBase + 628 ∧ t.mem = m ∧ t.regs 21 = readLE m (r 9) k ∧
  ∀ i, i ≠ 8 → i ≠ 21 → i ≠ 23 → i ≠ 24 → t.regs i = r i

private theorem loadField (r : Nat → Word) (m : Memory) (op : UInt8) (k : Nat)
    (pref : Prefix op k) (width : r 19 = -word k)
    (len : k ≤ (r 18).toNat) (cap : k ≤ (r 21).toNat)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m) :
    Arrives ⟨btcdRV64NextBase + 520, r, m⟩ (Loaded r m k) := by
  rcases pref with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rv_block mapped
    rw [width, ite_eq_left (by decide)]
    rv_block mapped
    rw [width, ite_eq_left (by decide)]
    rv_block mapped
    rw [width, ite_eq_right (by decide)]
    rv_block mapped
    have nonzero : r 18 ≠ 0 := by
      intro zero
      rw [zero] at len
      exact (by decide : ¬1 ≤ (0 : Word).toNat) len
    rw [ite_eq_right (fun h => nonzero (beq_iff_eq.mp h))]
    rv_block mapped 628
    refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
    intro i _ h21 h23 _
    simp [put_apply, h21, h23]
  · rv_block mapped
    rw [width, ite_eq_left (by decide)]
    rv_block mapped
    rw [width, ite_eq_right (by decide)]
    rv_block mapped
    change (2 : Word).toNat ≤ (r 21).toNat at cap
    rw [ite_eq_right (fun e => Nat.not_lt.mpr cap (of_decide_eq_true e))]
    rv_block mapped
    refine ⟨_, .refl, rfl, rfl, ?_, ?_⟩
    · exact twoBytes m (r 9)
    · intro i h8 h21 h23 h24
      simp [put_apply, h8, h21, h23, h24]
  · rv_block mapped
    rw [width, ite_eq_right (by decide)]
    rv_block mapped
    change (4 : Word).toNat ≤ (r 21).toNat at cap
    rw [ite_eq_right (fun e => Nat.not_lt.mpr cap (of_decide_eq_true e))]
    rv_block mapped
    refine ⟨_, .refl, rfl, rfl, ?_, ?_⟩
    · exact fourBytes m (r 9)
    · intro i h8 h21 h23 _
      simp [put_apply, h8, h21, h23]

/-- The machine has fetched the entire length and computed the adjusted
payload pointer, length and capacity. -/
def AtLength (r : Nat → Word) (m : Memory) (data : Word) (pos size cap k : Nat)
    (op : UInt8) (t : State) : Prop :=
  let heap := store64 m (r 2 + 112) (r 10)
  t.pc = btcdRV64NextBase + 656 ∧ t.mem = heap ∧ t.regs 5 = record btcdRV64OpcodesBase op ∧
  t.regs 6 = word pos ∧ t.regs 7 = word (size - (pos + 1 + k)) ∧
  t.regs 9 = payloadBase data pos k cap ∧ t.regs 18 = word (cap - (pos + 1 + k)) ∧
  t.regs 19 = -word k ∧ t.regs 21 = word (payloadLen heap data pos k) ∧
  t.regs 2 = r 2 ∧ t.regs 10 = r 10 ∧ t.regs 27 = r 27

/-- All three linked RV64 byte assembly paths compute the little-endian
length of the push before its signed checks. -/
theorem load_length {r : Nat → Word} {m : Memory} {data : Word} {pos size cap k : Nat}
    {op : UInt8} {s : State} (start : AtPrefix r m data pos size cap k op s)
    (pref : Prefix op k) (lt : pos < size) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (full : k ≤ size - (pos + 1)) (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next s.mem) :
    Arrives s (AtLength r m data pos size cap k op) := by
  have min := pref.width.2.2.2.1
  have nonzero : cap - (pos + 1) ≠ 0 := by omega
  obtain ⟨pc, cur, heap⟩ := s
  unfold AtPrefix at start
  simp only [ite_eq_left full, ite_eq_right nonzero] at start
  obtain ⟨rfl, rfl, ptr, index, size', address, len, width, cap', room, stride, sp, tok, g⟩ := start
  obtain ⟨l, c, order⟩ := field_bounds fits bound full
  obtain ⟨⟨q, regs, out⟩, path, loaded⟩ := loadField cur _ op k pref width
    (by rw [len]; exact l) (by rw [room]; exact c) mapped
  obtain ⟨pc', mem', bytes, keep⟩ := loaded
  change q = _ at pc'
  change out = _ at mem'
  subst q out
  change ∀ i, i ≠ 8 → i ≠ 21 → i ≠ 23 → i ≠ 24 → regs i = cur i at keep
  suffices rest : Arrives ⟨btcdRV64NextBase + 628, regs, store64 m (r 2 + 112) (r 10)⟩
      (AtLength r m data pos size cap k op) by
    obtain ⟨t, tail, ok⟩ := rest
    exact ⟨t, path.trans tail, ok⟩
  change Text.Mapped btcdRV64NextBase btcdRV64Next (store64 m (r 2 + 112) (r 10)) at mapped
  rv_block mapped
  simp (disch := decide) only [keep, len, stride]
  rw [ite_eq_right (fun h => Nat.not_lt.mpr order (of_decide_eq_true h))]
  rv_block mapped 656
  simp (disch := decide) only [keep, cap', width, size', stride, address]
  have decrement (x : Word) : x + -word k = x - word k := BitVec.add_neg_eq_sub
  have remCap : -word k + (word (cap - pos) + -1) = word (cap - (pos + 1 + k)) := by
    rw [← BitVec.add_assoc, BitVec.add_comm (-word k), decrement,
      after_header (by omega : pos < cap) (by omega)]
  have remSize : word (size - pos) + (-word k + -1) = word (size - (pos + 1 + k)) := by
    rw [← BitVec.add_assoc, decrement, after_header lt full]
  have sub (v : Word) : 0 - v = -v := BitVec.zero_sub v
  have mask := guarded_offset (word k) (by omega : cap - (pos + 1 + k) < 2 ^ 63)
  rw [remCap, remSize, sub, mask]
  dsimp only at bytes
  rw [address] at bytes
  refine ⟨_, .refl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (keep 5 (by decide) (by decide) (by decide) (by decide)).trans ptr
  · exact (keep 6 (by decide) (by decide) (by decide) (by decide)).trans index
  · exact (keep 19 (by decide) (by decide) (by decide) (by decide)).trans width
  · unfold payloadLen word
    rw [BitVec.ofNat_toNat]
    exact bytes
  · exact (keep 2 (by decide) (by decide) (by decide) (by decide)).trans sp
  · exact (keep 10 (by decide) (by decide) (by decide) (by decide)).trans tok
  · exact (keep 27 (by decide) (by decide) (by decide) (by decide)).trans g

/-- The signed RV64 branches reach the publication block exactly for a
length no greater than the remaining bytes. -/
theorem payload_bounds (cur : Nat → Word) (m : Memory) {n remaining : Nat}
    (field : cur 21 = word n) (avail : cur 7 = word remaining)
    (fits : n < 2 ^ 32) (short : remaining < 2 ^ 31)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m) :
    Arrives ⟨btcdRV64NextBase + 656, cur, m⟩ (fun t =>
      t.pc = (if n ≤ remaining then btcdRV64NextBase + 796 else btcdRV64NextBase + 670) ∧
      t.mem = m ∧ ∀ i, i ≠ 7 → i ≠ 20 → t.regs i = cur i) := by
  have iff := signed_payload fits short
  unfold signed32 at iff
  rv_block mapped
  simp only [field, avail, decide_eq_true_eq, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
  by_cases oversize : ((word remaining).truncate 32).toInt < ((word n).truncate 32).toInt
  · rw [ite_eq_left oversize, ite_eq_right (fun h => (not_le.mpr oversize) (iff.mpr h).1)]
    exact ⟨_, .refl, rfl, rfl, fun i h j => by
      simp only [put_apply, ite_eq_right h, ite_eq_right j, ite_self]⟩
  rw [ite_eq_right oversize]
  rv_block mapped
  have take : 0 ≤ ((word n).truncate 32).toInt ↔ n ≤ remaining :=
    (and_iff_right (le_of_not_gt oversize)).symm.trans iff
  simp only [decide_eq_true_eq, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
    show (0 : Word).toInt = 0 from rfl, take]
  refine ⟨_, .refl, ?_, rfl, fun i h j => by
    simp only [put_apply, ite_eq_right h, ite_eq_right j, ite_self]⟩
  split <;> rfl

end BtcLean.Impl.ISA.RV64.Next
