import BtcLean.Impl.ISA.Field
import BtcLean.Impl.ISA.X86.Prefix

/-!
  # Loading the PUSHDATA length on x86-64

  A complete header can still describe an invalid push. This stage
  shares the field loads between the two outcomes of the signed checks.

  Checked claims:
  * `load_length` decodes each field width, computes the remaining
    length and capacity, and selects the payload base.
  * `payload_bounds` takes the publication path iff the body fits.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

private theorem fourBytes (m : Memory) (a : Word) :
    ((readLE m a 4).truncate 32).zeroExtend 64 = readLE m a 4 := by
  simp only [readLE]
  bv_decide

private def Loaded (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) : Prop :=
  t.pc = btcdAMD64NextBase + 643 ∧ t.mem = m ∧ t.fsBase = fs ∧
  t.flags = .compare true (r 6) (r 10) ∧ t.regs 15 = readLE m (r 1 + r 15) k ∧
  ∀ i, i ≠ 15 → t.regs i = r i

private theorem loadField (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (op : UInt8) (k : Nat) (pref : Prefix op k) (width : r 9 = -word k)
    (len : k ≤ (r 10).toNat) (cap : k ≤ (r 11).toNat)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m) :
    Arrives ⟨btcdAMD64NextBase + 553, r, f, m, fs⟩ (Loaded r m fs k) := by
  rcases pref with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · x86_block mapped
    rw [width, ite_eq_left (by decide)]
    x86_block mapped
    rw [width, ite_eq_left (by decide)]
    x86_block mapped
    rw [width, ite_eq_right (by decide)]
    x86_block mapped
    have nonzero : r 10 ≠ 0 := by
      intro zero
      rw [zero] at len
      exact (by decide : ¬1 ≤ (0 : Word).toNat) len
    rw [Bool.false_or, ite_eq_right (fun h => nonzero (beq_iff_eq.mp h))]
    x86_block mapped 643
    simp only [zeroAdd, addZero]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, fun i h => by simp only [put_apply, ite_eq_right h]⟩
  · x86_block mapped
    rw [width, ite_eq_left (by decide)]
    x86_block mapped
    rw [width, ite_eq_right (by decide)]
    x86_block mapped
    change (2 : Word).toNat ≤ (r 11).toNat at cap
    rw [ite_eq_right (fun e => Nat.not_lt.mpr cap (of_decide_eq_true e))]
    x86_block mapped
    simp only [zeroAdd, addZero]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, fun i h => by simp only [put_apply, ite_eq_right h]⟩
  · x86_block mapped
    rw [width, ite_eq_right (by decide)]
    x86_block mapped
    change (4 : Word).toNat ≤ (r 11).toNat at cap
    rw [ite_eq_right (fun e => Nat.not_lt.mpr cap (of_decide_eq_true e))]
    x86_block mapped
    simp only [zeroAdd, addZero]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, fourBytes _ _,
      fun i h => by simp only [put_apply, ite_eq_right h]⟩

/-- All three field widths reach the signed tests with the decoded
length and a correctly adjusted slice of the rest of the script. -/
def AtLength (r : Nat → Word) (m : Memory) (fs data : Word) (pos size cap k : Nat)
    (op : UInt8) (t : State) : Prop :=
  let heap := store64 (store64 m (r 4 + 120) (r 0)) (r 4 + 72) (record btcdAMD64OpcodesBase op)
  t.pc = btcdAMD64NextBase + 678 ∧ t.mem = heap ∧ t.fsBase = fs ∧
  t.regs 1 = payloadBase data pos k cap ∧ t.regs 6 = word k ∧
  t.regs 8 = word (cap - (pos + 1 + k)) ∧ t.regs 12 = word (size - (pos + 1 + k)) ∧
  t.regs 13 = ((word pos).truncate 32).zeroExtend 64 ∧
  t.regs 15 = word (payloadLen heap data pos k) ∧
  t.regs 2 = btcdAMD64OpcodesBase ∧ t.regs 3 = op.toBitVec.zeroExtend 64 * 32 ∧
  t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 0 = r 0 ∧ t.regs 14 = r 14 ∧
  t.regs 46 = r 46 ∧ t.regs 47 = r 47

/-- The linked x86-64 loads recover the full little-endian PUSHDATA field
before testing the signed length. -/
theorem load_length {r : Nat → Word} {m : Memory} {fs data : Word} {pos size cap k : Nat}
    {op : UInt8} {s : State} (start : AtPrefix r m fs data pos size cap k op s)
    (pref : Prefix op k) (lt : pos < size) (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (full : k ≤ size - (pos + 1)) (mapped : Mapped btcdAMD64NextBase btcdAMD64Next s.mem) :
    Arrives s (AtLength r m fs data pos size cap k op) := by
  have min := pref.width.2.2.2.1
  have nonzero : cap - (pos + 1) ≠ 0 := by omega
  obtain ⟨pc, cur, f, heap, seg⟩ := s
  unfold AtPrefix at start
  simp only [ite_eq_left full, ite_eq_right nonzero] at start
  obtain ⟨rfl, rfl, hseg, stride, address, cap', width, len, room, size', index, off, ptr, table,
    offset, sp, bp, tok, g, lo, hi⟩ := start
  change seg = fs at hseg
  subst seg
  obtain ⟨l, c, order⟩ := field_bounds fits bound full
  obtain ⟨⟨q, regs, flags, out, base⟩, path, loaded⟩ := loadField cur f _ fs op k pref width
    (by rw [len]; exact l) (by rw [room]; exact c) mapped
  obtain ⟨pc', mem', seg', flags', bytes, keep⟩ := loaded
  dsimp only at pc' mem' seg' flags' bytes keep mapped
  subst q out base flags
  suffices rest : Arrives ⟨btcdAMD64NextBase + 643, regs, .compare true (cur 6) (cur 10),
      store64 (store64 m (r 4 + 120) (r 0)) (r 4 + 72) (record btcdAMD64OpcodesBase op), fs⟩
      (AtLength r m fs data pos size cap k op) by
    obtain ⟨t, tail, ok⟩ := rest
    exact ⟨t, path.trans tail, ok⟩
  x86_block mapped
  have pass : (decide ((word k).toNat < (word (size - (pos + 1))).toNat) ||
      word k == word (size - (pos + 1))) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact (Nat.lt_or_eq_of_le order).imp_right BitVec.eq_of_toNat_eq
  rw [stride, len, pass, ite_eq_right (by decide)]
  x86_block mapped 678
  simp (disch := decide) only [keep, cap', stride, size', address]
  have pred (w : Word) : w - 1 = w + -1 := BitVec.add_neg_eq_sub.symm
  simp only [zeroAdd, pred, after_header lt full,
    after_header (k := k) (by omega : pos < cap) (by omega)]
  rw [BitVec.and_comm, guarded_offset (word k) (by omega : cap - (pos + 1 + k) < 2 ^ 63),
    BitVec.add_comm _ (data + word (pos + 1))]
  rw [ptr, off] at bytes
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, (keep 6 (by decide)).trans stride, rfl, rfl,
    (keep 13 (by decide)).trans index, ?_, (keep 2 (by decide)).trans table,
    (keep 3 (by decide)).trans offset, (keep 4 (by decide)).trans sp, (keep 5 (by decide)).trans bp,
    (keep 0 (by decide)).trans tok, (keep 14 (by decide)).trans g, (keep 46 (by decide)).trans lo,
    (keep 47 (by decide)).trans hi⟩
  unfold payloadLen word
  rw [BitVec.ofNat_toNat]
  exact bytes

/-- The signed x86-64 branches reach the publication block exactly for a
length no greater than the remaining bytes. -/
theorem payload_bounds (cur : Nat → Word) (flags : Flags) (m : Memory) (fs : Word)
    {n remaining : Nat} (field : cur 15 = word n) (avail : cur 12 = word remaining)
    (fits : n < 2 ^ 32) (short : remaining < 2 ^ 31)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m) :
    Arrives ⟨btcdAMD64NextBase + 678, cur, flags, m, fs⟩ (fun t =>
      t.pc = (if n ≤ remaining then btcdAMD64NextBase + 839 else btcdAMD64NextBase + 692) ∧
      t.regs = cur ∧ t.mem = m ∧ t.fsBase = fs) := by
  have iff := signed_payload fits short
  unfold signed32 at iff
  x86_block mapped
  simp only [field, avail, decide_eq_true_eq]
  by_cases oversize : ((word remaining).truncate 32).toInt < ((word n).truncate 32).toInt
  · rw [ite_eq_left oversize, ite_eq_right (fun h => (not_le.mpr oversize) (iff.mpr h).1)]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right oversize]
  x86_block mapped
  have take : 0 ≤ ((word n).truncate 32).toInt ↔ n ≤ remaining :=
    (and_iff_right (le_of_not_gt oversize)).symm.trans iff
  simp only [decide_eq_true_eq, field, take]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl⟩
  split <;> rfl

end BtcLean.Impl.ISA.X86.Next
