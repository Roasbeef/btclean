import BtcLean.Impl.ISA.RV64.MultisigWalking

/-!
  # The head of the walk of the RV64 OP_CHECKMULTISIG opcode

  The walk pairs the signatures with the keys. It stops when no signature is
  left or when fewer keys than signatures are left. Otherwise it loads the
  next key and the current signature.

  Checked claims:
  * Each straight run of these instructions ends at the stated address, with
    the stated registers and memory.
  * An empty signature and a signature that the parser refused before skip the
    parser.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}
variable {src len cap keys sigs n k i left more : Word}

/-- No signature is left. -/
theorem walkDone (seat : Seat p sp vm m)
    (w : Walking sp vm src len cap keys sigs n k i left more r) (done : left.toInt ≤ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1570, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 2438 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 7 = 24 ∧ t.regs 10 = vm ∧ t.regs 18 = left ∧ t.mem = m) := by
  enter_piece 1570 10
  rw [ite_eq_left (by simpa [w.left] using done)]
  subst eq
  exact ⟨_, .refl, rfl, w.stack, rfl, w.width, w.engine, w.left, rfl⟩

/-- Fewer keys than signatures are left. -/
theorem walkShort (seat : Seat p sp vm m)
    (w : Walking sp vm src len cap keys sigs n k i left more r) (some : 0 < left.toInt)
    (short : (more + -1).toInt < left.toInt) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1570, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 2438 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 7 = 24 ∧ t.regs 10 = vm ∧ t.regs 18 = left ∧ t.mem = m) := by
  enter_piece 1570 10
  rw [ite_eq_right (by simpa [w.left] using some)]
  rv_block mapped
  simp only [w.left, w.more]
  rw [ite_eq_left (by simpa using short)]
  subst eq
  exact ⟨_, .refl, rfl, w.stack, rfl, w.width, w.engine, w.left, rfl⟩

/-- The walk loads the next key and the next signature. -/
theorem walkLoad {j rec kptr klen kcap size slot row : Word} (seat : Seat p sp vm m)
    (w : Walking sp vm src len cap keys sigs n k i left more r) (used : r 13 + 1 = j)
    (some : 0 < left.toInt) (enough : left.toInt ≤ (more + -1).toInt) (inner : i.toNat < k.toNat)
    (fits : j.toNat < n.toNat) (rowAt : r 13 * 24 + (24 + keys) = row)
    (slotAt : i <<< 3 + sigs = slot) (span : Span p.readable row 24) (align : row.toNat % 8 = 0)
    (rowFar : DisjointRead sp 520 row 24) (t0 : readLE m row 8 = kptr)
    (t8 : readLE m (row + 8) 8 = klen) (t16 : readLE m (row + 16) 8 = kcap)
    (cell : DataAccess p.readable slot 8) (cellFar : DisjointRead sp 520 slot 8)
    (at_ : readLE m slot 8 = rec) (recSpan : Span p.readable rec 32) (recAlign : rec.toNat % 8 = 0)
    (recFar : DisjointRead sp 648 rec 32) (r8 : readLE m (rec + 8) 8 = size) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1570, r, m⟩ (fun t =>
      t.pc = (if size = 0 then btcdRV64OpCheckMultiSigBase + 2274 else
        btcdRV64OpCheckMultiSigBase + 1638) ∧ t.regs 27 = r 27 ∧
        Walking sp vm src len cap keys sigs n k i left (more + -1) t.regs ∧ t.regs 13 = kcap ∧
        t.regs 19 = rec ∧ t.regs 20 = j ∧ t.regs 21 = size ∧ t.regs 22 = kptr ∧ t.regs 23 = klen ∧
        t.mem = puts m sp [(224, 8, left), (200, 8, j), (232, 8, more + -1), (144, 8, i)]) := by
  have shift (c : Word) : r 13 * 24 + (24 + (keys + c)) = row + c := by
    rw [← rowAt]; simp only [BitVec.add_assoc]
  enter_piece 1570 68
  rw [ite_eq_right (by simpa [w.left] using some)]
  rv_block mapped
  simp only [w.left, w.more]
  rw [ite_eq_right (by simpa using enough)]
  rv_block mapped
  simp only [w.index, w.count]
  rw [ite_eq_right (by simpa using inner)]
  rv_block mapped
  simp only [w.index, w.total, w.sigs, used]
  rw [ite_eq_right (by simpa using fits)]
  rv_block mapped
  have stack := w.stack
  piece_run [w.left, w.more, w.index, w.keys, w.width, used, rowAt, slotAt, shift, rowFar.skip,
    rowFar.skip_base,
    cellFar.skip_base, at_, recFar.skip, t0, t8, t16, r8]
  refine ⟨cell, slot_first 8 span align (by decide) (by decide),
    Spend.rvSlot span align (by decide) (by decide) (by decide),
    Spend.rvSlot span align (by decide) (by decide) (by decide),
    Spend.rvSlot recSpan recAlign (by decide) (by decide) (by decide), ?_⟩
  subst eq
  refine ⟨_, .refl, ?_, rfl, ⟨stack, w.source, w.length, w.room, w.width, rfl, w.engine, w.index,
    w.count,
    w.keys, w.sigs, w.total, w.left⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases zero : size = 0
  · simp only [zero]; rfl
  · simp only [beq_eq_false_iff_ne.mpr zero, ite_eq_right zero]; rfl

/-- The walk saves the key and the signature, and asks if the signature was parsed before. -/
theorem walkHold {rec ptr size scap byte flag tail : Word} (seat : Seat p sp vm m)
    (w : Walking sp vm src len cap keys sigs n k i left more r) (at_ : r 19 = rec)
    (long : r 21 = size) (recSpan : Span p.readable rec 32) (recAlign : rec.toNat % 8 = 0)
    (recFar : DisjointRead sp 648 rec 32) (r0 : readLE m rec 8 = ptr)
    (r16 : readLE m (rec + 16) 8 = scap) (r25 : readLE m (rec + 25) 1 = flag)
    (place : ptr + (size + -1) = tail) (last : p.readable tail)
    (lastFar : DisjointRead sp 520 tail 1) (hash : readLE m tail 1 = byte) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1638, r, m⟩ (fun t =>
      t.pc = (if flag = 0 then btcdRV64OpCheckMultiSigBase + 1690 else
        btcdRV64OpCheckMultiSigBase + 1678) ∧ t.regs 27 = r 27 ∧
        Walking sp vm src len cap keys sigs n k i left more t.regs ∧ t.regs 13 = r 13 ∧
        t.regs 19 = rec ∧ t.regs 20 = r 20 ∧ t.regs 21 = size + -1 ∧ t.regs 22 = r 22 ∧
        t.regs 23 = r 23 ∧
        t.regs 24 = ptr ∧ t.regs 25 = byte ∧ t.regs 28 = scap ∧
        t.mem = puts m sp [(208, 8, r 23), (336, 8, r 22), (216, 8, r 13), (320, 8, ptr), (152, 8,
          size + -1), (176, 8, scap), (84, 4, byte)]) := by
  have turn : size + (18446744073709551615#64 + ptr) = tail := by
    rw [← place]
    change size + (-1 + ptr) = _
    ac_rfl
  have stack := w.stack
  have a0 := slot_first 8 recSpan recAlign (by decide) (by decide)
  have a16 : DataAccess p.readable (rec + 16) 8 :=
    Spend.rvSlot recSpan recAlign (by decide) (by decide) (by decide)
  have a25 : DataAccess p.readable (rec + 25) 1 :=
    Spend.rvSlot recSpan recAlign (by decide) (by decide) (by decide)
  have aLast := byte_access last
  enter_piece 1638 40
  piece_run [at_, long, recFar.skip, recFar.skip_base, r0, r16, r25, turn, hash, lastFar.skip_base,
    a0, a16, a25, aLast]
  subst eq
  refine ⟨_, .refl, ?_, rfl, still w, rfl, at_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases zero : flag = 0
  · simp only [zero]; rfl
  · simp only [beq_eq_false_iff_ne.mpr zero, ite_eq_right zero]; rfl

/-- The signature was parsed before, and it is not a good one. -/
theorem walkSkip {rec : Word} (seat : Seat p sp vm m)
    (w : Walking sp vm src len cap keys sigs n k i left more r) (at_ : r 19 = rec)
    (recSpan : Span p.readable rec 32) (recAlign : rec.toNat % 8 = 0)
    (r24 : readLE m (rec + 24) 1 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1678, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1568 ∧ t.regs 27 = r 27 ∧
        Walking sp vm src len cap keys sigs n k i left more t.regs ∧ t.regs 20 = r 20 ∧
        t.mem = m) := by
  have stack := w.stack
  have a24 : DataAccess p.readable (rec + 24) 1 :=
    Spend.rvSlot recSpan recAlign (by decide) (by decide) (by decide)
  enter_piece 1678 8
  piece_run [at_, a24, r24]
  subst eq
  exact ⟨_, .refl, rfl, rfl, still w, rfl, rfl⟩

/-- The walk goes back to its head. -/
theorem walkBack (seat : Seat p sp vm m)
    (w : Walking sp vm src len cap keys sigs n k i left more r) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1568, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1570 ∧ t.regs 27 = r 27 ∧
        Walking sp vm src len cap keys sigs n k i left more t.regs ∧ t.regs 13 = r 20 ∧
        t.mem = m) := by
  refine region_enter (isa_region btcdRV64OpCheckMultiSig 1568 2).property seat.image
    seat.run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped 2
  subst eq
  exact ⟨_, .refl, rfl, rfl, still w, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
