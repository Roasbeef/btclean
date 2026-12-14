import BtcLean.Impl.ISA.RV64.NextPushAccess
import BtcLean.Impl.ISA.RV64.Field

/-!
  # Checked RV64 length fields for PUSHDATA

  The length is assembled from individual bytes. A script may place
  the two- or four-byte field at an unaligned address, so the proof
  uses only the bounds of the script for permission to read each byte.

  Checked claims:
  * With a complete header the linked path loads its little-endian
    length and computes the remaining space and payload address.
  * The signed comparisons admit a complete body.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 16384

variable {p : Permissions} {r : Nat → Word} {m : Memory} {data : Word} {bytes : List UInt8}
  {pos cap k : Nat} {lt : pos < bytes.length}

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
    (read : Span p.readable (r 9) k) (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m) :
    CheckedArrives p ⟨btcdRV64NextBase + 520, r, m⟩ (Loaded r m k) := by
  have first : DataAccess p.readable (r 9) 1 := by
    have lo := pref.width.2.2.2.1
    exact ⟨Nat.mod_one _, by simpa using read.field 0 1 lo⟩
  have byte (i : Nat) (hi : i < k) : DataAccess p.readable (r 9 + word i) 1 :=
    ⟨Nat.mod_one _, read.field i 1 hi⟩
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
    refine ⟨first, _, .refl, rfl, rfl, rfl, ?_⟩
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
    refine ⟨first, byte 1 (by decide), _, .refl, rfl, rfl, ?_, ?_⟩
    · exact twoBytes m (r 9)
    · intro i h8 h21 h23 h24
      simp [put_apply, h8, h21, h23, h24]
  · rv_block mapped
    rw [width, ite_eq_right (by decide)]
    rv_block mapped
    change (4 : Word).toNat ≤ (r 21).toNat at cap
    rw [ite_eq_right (fun e => Nat.not_lt.mpr cap (of_decide_eq_true e))]
    rv_block mapped
    refine ⟨first, byte 1 (by decide), byte 2 (by decide), byte 3 (by decide),
      _, .refl, rfl, rfl, ?_, ?_⟩
    · exact fourBytes m (r 9)
    · intro i h8 h21 h23 _
      simp [put_apply, h8, h21, h23]

/-- The linked width test reaches the first field load on a complete
header and branches to the short-header error otherwise. -/
theorem checked_header (h : PushAccess p r m data bytes pos cap lt)
    (pref : Prefix bytes[pos] k) :
    CheckedArrives p ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = (if k ≤ bytes.length - (pos + 1) then btcdRV64NextBase + 520 else
        btcdRV64NextBase + 988) ∧ t.mem = spilled r m ∧
      t.regs 5 = record btcdRV64OpcodesBase bytes[pos] ∧ t.regs 6 = word pos ∧
      t.regs 7 = word (bytes.length - pos) ∧
      t.regs 9 = data + (if cap - (pos + 1) = 0 then 0 else word (pos + 1)) ∧
      t.regs 18 = word (bytes.length - (pos + 1)) ∧ t.regs 19 = -word k ∧
      t.regs 20 = word (cap - pos) ∧ t.regs 21 = word (cap - (pos + 1)) ∧ t.regs 22 = word k ∧
      t.regs 2 = frame (r 2) ∧ t.regs 10 = r 10 ∧ t.regs 27 = r 27) := by
  have neg := pref.negative
  have ne : OpcodeTable.width bytes[pos] ≠ 1 := by
    rw [pref.width.1]
    intro eq
    rw [eq] at neg
    exact (by decide : ¬(1 : Word).toInt < 0) neg
  obtain ⟨⟨pc, cur, heap⟩, path, dest, mem, ptr, index, len, idx, base, width, space,
    sp, tok, g⟩ := h.branch ne
  dsimp only at dest mem ptr index len idx base width space sp tok g
  have le : (-word k).toInt ≤ (1 : Word).toInt := Int.le_trans (Int.le_of_lt neg) (by decide)
  rw [pref.width.1, ite_eq_left le] at dest
  subst pc heap
  have ex := h.entry.text
  have image : Text.Mapped btcdRV64NextBase btcdRV64Next (spilled r m) :=
    CheckedTrace.mapped path h.mapped ex.2
  have fits := h.fits
  have limit := h.limit
  apply arrivesAfter path
  rv_block image
  have skip : ¬(0 : Word).toInt ≤ (-word k).toInt := Int.not_le.mpr neg
  rw [width, pref.width.1, ite_eq_right (fun e => skip (of_decide_eq_true e))]
  rv_block image
  rw [idx, len, width, pref.width.1, base, space, word_sub (by omega : pos ≤ cap),
    word_sub (by omega : pos ≤ bytes.length), remainder lt, remainder (by omega : pos < cap)]
  have sub (v : Word) : 0 - v = -v := BitVec.zero_sub v
  have step : word pos + 1 = word (pos + 1) := BitVec.ofNat_add_ofNat pos 1
  have max := pref.width.2.2.2.2
  simp only [sub, BitVec.neg_neg, step, guarded_offset _ (by omega : cap - (pos + 1) < 2 ^ 63)]
  rw [word_signed (by omega : bytes.length - (pos + 1) < 2 ^ 63),
    word_signed (by omega : k < 2 ^ 63)]
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  refine ⟨_, .refl, ?_, rfl, ptr, index, rfl, BitVec.add_comm _ _, rfl, width.trans pref.width.1,
    rfl, rfl, rfl, sp, tok, g⟩
  by_cases full : k ≤ bytes.length - (pos + 1)
  · rw [ite_eq_left full, ite_eq_right (Nat.not_lt.mpr full)]
    rfl
  · rw [ite_eq_right full, ite_eq_left (Nat.lt_of_not_ge full)]
    rfl

/-- On any complete PUSHDATA header, Next reads the field from the
represented script, computes its payload address and remaining bounds,
and reaches the signed comparison. -/
theorem checked_length (h : PushAccess p r m data bytes pos cap lt)
    (pref : Prefix bytes[pos] k) (full : k ≤ bytes.length - (pos + 1)) :
    CheckedArrives p ⟨btcdRV64NextBase, r, m⟩
      (AtLength (put r 2 (frame (r 2))) (advanced r m) data pos bytes.length cap k bytes[pos]) := by
  obtain ⟨⟨pc, cur, heap⟩, start, dest, mem, ptr, index, size', address, len, width, cap',
    room, stride, sp, tok, g⟩ := checked_header h pref
  dsimp only at dest mem ptr index size' address len width cap' room stride sp tok g
  have min := pref.width.2.2.2.1
  have fits := h.fits
  rw [ite_eq_left full] at dest
  rw [ite_eq_right (by omega : cap - (pos + 1) ≠ 0)] at address
  subst pc heap
  have ex := h.entry.text
  have mapped : Text.Mapped btcdRV64NextBase btcdRV64Next (spilled r m) :=
    CheckedTrace.mapped start h.mapped ex.2
  have bound := h.limit
  have read : Span p.readable (cur 9) k := by
    rw [address]
    exact h.lookup.2.2.1.field (pos + 1) k (by omega)
  obtain ⟨l, c, order⟩ := field_bounds fits bound full
  obtain ⟨⟨q, regs, out⟩, path, loaded⟩ := loadField cur _ bytes[pos] k pref width
    (by rw [len]; exact l) (by rw [room]; exact c) read ex mapped
  obtain ⟨pc', mem', field, keep⟩ := loaded
  dsimp only at pc' mem' field keep
  subst q out
  apply arrivesAfter (start.trans path)
  rv_block mapped
  simp (disch := decide) only [keep, len, stride]
  rw [ite_eq_right (fun h => Nat.not_lt.mpr order (of_decide_eq_true h))]
  rv_block mapped 656
  simp (disch := decide) only [keep, cap', width, size', stride, address]
  have decrement (x : Word) : x + -word k = x - word k := BitVec.add_neg_eq_sub
  have remCap : -word k + (word (cap - pos) + -1) = word (cap - (pos + 1 + k)) := by
    rw [← BitVec.add_assoc, BitVec.add_comm (-word k), decrement,
      after_header (by omega : pos < cap) (by omega)]
  have remSize : word (bytes.length - pos) + (-word k + -1) =
      word (bytes.length - (pos + 1 + k)) := by
    rw [← BitVec.add_assoc, decrement, after_header lt full]
  have sub (v : Word) : 0 - v = -v := BitVec.zero_sub v
  have mask := guarded_offset (word k) (by omega : cap - (pos + 1 + k) < 2 ^ 63)
  rw [remCap, remSize, sub, mask]
  rw [address] at field
  refine ⟨_, .refl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (keep 5 (by decide) (by decide) (by decide) (by decide)).trans ptr
  · exact (keep 6 (by decide) (by decide) (by decide) (by decide)).trans index
  · exact (keep 19 (by decide) (by decide) (by decide) (by decide)).trans width
  · unfold payloadLen word
    rw [BitVec.ofNat_toNat]
    exact field
  · exact (keep 2 (by decide) (by decide) (by decide) (by decide)).trans sp
  · exact (keep 10 (by decide) (by decide) (by decide) (by decide)).trans tok
  · exact (keep 27 (by decide) (by decide) (by decide) (by decide)).trans g

/-- The signed RV64 branches reach the publication block exactly for a
length no greater than the remaining bytes. -/
theorem checked_payload_bounds (cur : Nat → Word) (m : Memory) {n remaining : Nat}
    (field : cur 21 = word n) (avail : cur 7 = word remaining)
    (fits : n < 2 ^ 32) (short : remaining < 2 ^ 31)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m) :
    CheckedArrives p ⟨btcdRV64NextBase + 656, cur, m⟩ (fun t =>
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

/-- The signed length comparisons pass when the declared unsigned
length fits the remaining bytes of a representable script. -/
theorem checked_payload (cur : Nat → Word) (m : Memory) {n remaining : Nat}
    (field : cur 21 = word n) (avail : cur 7 = word remaining)
    (full : n ≤ remaining) (short : remaining < 2 ^ 31)
    (ex : TextAccess p btcdRV64NextBase btcdRV64Next.size)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m) :
    CheckedArrives p ⟨btcdRV64NextBase + 656, cur, m⟩ (fun t =>
      t.pc = btcdRV64NextBase + 796 ∧ t.mem = m ∧ ∀ i, i ≠ 7 → i ≠ 20 → t.regs i = cur i) := by
  obtain ⟨t, path, branch, kept⟩ :=
    checked_payload_bounds cur m field avail (by omega) short ex mapped
  rw [ite_eq_left full] at branch
  exact ⟨t, path, branch, kept⟩

end BtcLean.Impl.ISA.RV64.Next
