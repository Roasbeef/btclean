import BtcLean.Impl.ISA.X86.InterpreterLockTimeCode

/-!
  # Core's CheckSequence on x86-64

  Checked claims:
  * `sequenceBody`: the function returns the answer of the reference and
    changes only its own stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (sequenceAnswer)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m base : Memory} {fs sp obj num tx rows back guard : Word}
  {r g : Nat → Word} {f : Flags} {i : Nat} {version lock sequence : BitVec 32} {v : Int}
  {bit : Bool}

/-- The epilogue returns the low byte of RCX. -/
private theorem sequenceLeave (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551584#64) (user : back.toNat < 2 ^ 47)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (saved : readLE m (sp + 18446744073709551592#64) 8 = guard)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (keep : Changes (spots sp timelockSlots) base m) (kept : ∀ j ∈ calleeSaved, j ≠ 4 → r j = g j)
    (answer : (r 1).truncate 8 = if bit then 1#8 else 0#8) :
    CheckedArrives p ⟨coreAMD64CheckSequenceBase + 104, r, f, m, fs⟩
      (TimelockDone sp fs back g base bit) := by
  have linked := (helpers .sequence).1
  have ex := (helpers .sequence).2
  simp only [Helper.base, Helper.image] at linked ex
  x86_steps 1 linked ex room [top, saved, guardAt, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.add_zero]
  x86_norm [link]
  refine ⟨by stack_access room, user, rfl, rfl, fun j mem => ?_, rfl, keep, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [put_apply] using kept _ (by simp [calleeSaved]) (by decide)
  · simpa [put_apply] using answer

/-- The low bits of the input's sequence. -/
private theorem masked_sequence (s : BitVec 32) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 s &&& 4259839#64))).toNat =
      s.toNat &&& 4259839 := by
  have : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 s &&& 4259839#64)) =
      BitVec.zeroExtend 64 s &&& 4259839#64 := by bv_decide
  rw [this, BitVec.toNat_and]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by have := s.isLt; omega)]
  rfl

/-- The low bits of the operand. -/
private theorem masked_number (pos : 0 ≤ v) (less : v < 2 ^ 63) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofInt 64 v &&& 4259839#64))).toNat =
      v.toNat &&& 4259839 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le pos
  have : ∀ x : Word, BitVec.zeroExtend 64 (BitVec.truncate 32 (x &&& 4259839#64)) =
      x &&& 4259839#64 := by intro x; bv_decide
  rw [this, BitVec.toNat_and, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-- A 32-bit value stays the same. -/
private theorem twice (x : BitVec 32) : BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 x : Word)) = (BitVec.zeroExtend 64 x : Word) := by bv_decide

/-- The branch on the type flag. -/
private theorem type_flag (x : Word) : (decide (x.toNat < (BitVec.zeroExtend 64
    (BitVec.truncate 32 4194303#64) : Word).toNat) ||
    x == BitVec.zeroExtend 64 (BitVec.truncate 32 4194303#64)) = decide (x.toNat ≤ 4194303) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq,
    ← BitVec.toNat_inj, show (BitVec.zeroExtend 64 (BitVec.truncate 32 4194303#64) : Word).toNat =
      4194303 by decide]
  omega

/-- Comparisons of small numbers as signed words. -/
private theorem signed_small {x y : Word} (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    decide (x.toInt ≤ y.toInt) = decide (x.toNat ≤ y.toNat) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, ite_eq_left (by omega),
    ite_eq_left (by omega), decide_eq_decide]
  exact Int.ofNat_le

/-- The two comparisons after the test of the input's type flag `flag`. -/
private theorem sequenceCompare {Q : State → Prop} {x y : Word} (flag : Bool)
    (helpers : StackHelpers p m) (_room : StackRoom p 65760 1856 0 sp)
    (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31)
    (zero : r 0 = x) (two : r 2 = y) (one : r 1 = 0)
    (done : ∀ {g : Nat → Word} {h : Flags}, (∀ j ∈ [3, 4, 5, 12, 13, 14, 15], g j = r j) →
      (g 1).truncate 8 = (if (decide (y.toNat ≤ 4194303) == !flag) && decide (y.toNat ≤ x.toNat)
        then 1#8 else 0#8) →
      CheckedArrives p ⟨coreAMD64CheckSequenceBase + 104, g, h, m, fs⟩ Q) :
    CheckedArrives p ⟨coreAMD64CheckSequenceBase + (if flag then 82 else 128), r, f, m, fs⟩ Q := by
  have linked := (helpers .sequence).1
  have ex := (helpers .sequence).2
  simp only [Helper.base, Helper.image] at linked ex
  have limit := signed_small hy (show (4194303#64).toNat < 2 ^ 31 by decide)
  rw [show (4194303#64).toNat = 4194303 from rfl] at limit
  have above : decide ((4194303#64).toInt < y.toInt) = !decide (y.toNat ≤ 4194303) := by
    rw [← limit, ← decide_not, decide_eq_decide, not_le]
  have order := signed_small hy hx
  cases flag
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at done ⊢
    x86_steps 1 linked ex _room [zero, two, one, above]
    by_cases b : y.toNat ≤ 4194303
    · simp only [b, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at done ⊢
      x86_steps 1 linked ex _room [zero, two, one, order]
      exact done (by simp [put_apply]) (setcc_low _ _)
    · simp only [b, decide_false, Bool.not_false, ↓reduceIte] at done ⊢
      exact done (by simp) (by simp [one])
  · simp only [↓reduceIte, Bool.not_true] at done ⊢
    x86_steps 1 linked ex _room [zero, two, one, limit]
    by_cases b : y.toNat ≤ 4194303
    · simp only [b, decide_true, ↓reduceIte] at done ⊢
      exact done (by simp) (by simp [one])
    · simp only [b, decide_false, Bool.false_eq_true, ↓reduceIte] at done ⊢
      x86_steps 1 linked ex _room [zero, two, one, order] 104
      exact done (by simp [put_apply]) (setcc_low _ _)

/-- The version is at least two and the sequence has no disable bit. The code
compares the low bits. -/
private theorem sequenceRest {Q : State → Prop} (helpers : StackHelpers p m)
    (_room : StackRoom p 65760 1856 0 sp)
    (reads : TimelockReads p m obj tx rows num i version lock sequence v)
    (two : 2 ≤ version.toNat) (active : sequence.msb = false)
    (six : r 6 = num) (zero : r 0 = sequence.zeroExtend 64) (one : r 1 = 0)
    (done : ∀ {g : Nat → Word} {h : Flags} (bit : Bool), sequenceAnswer version sequence v = bit →
      (∀ j ∈ [3, 4, 5, 12, 13, 14, 15], g j = r j) →
      (g 1).truncate 8 = (if bit then 1#8 else 0#8) →
      CheckedArrives p ⟨coreAMD64CheckSequenceBase + 104, g, h, m, fs⟩ Q) :
    CheckedArrives p ⟨coreAMD64CheckSequenceBase + 61, r, f, m, fs⟩ Q := by
  have linked := (helpers .sequence).1
  have ex := (helpers .sequence).2
  simp only [Helper.base, Helper.image] at linked ex
  have nr := reads.numRead
  have lowX := masked_sequence sequence
  have lowY := masked_number reads.pos reads.less
  have small (n : Nat) : n &&& 4259839 < 2 ^ 31 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  x86_steps 1 linked ex _room [six, zero, one, reads.number, twice, type_flag] 104
  rw [lowX]
  have answer : sequenceAnswer version sequence v =
      ((decide (v.toNat &&& 4259839 ≤ 4194303) ==
        !!decide (sequence.toNat &&& 4259839 ≤ 4194303)) &&
        decide (v.toNat &&& 4259839 ≤ sequence.toNat &&& 4259839)) := by
    rw [sequenceAnswer, active, decide_eq_true two, Bool.not_not, Bool.beq_comm]
    rfl
  by_cases a : sequence.toNat &&& 4259839 ≤ 4194303
  · simp only [a, decide_true, ↓reduceIte, Bool.not_true] at answer ⊢
    refine sequenceCompare false helpers _room (lowX ▸ small sequence.toNat) (lowY ▸ small v.toNat)
      rfl rfl one fun kept low => done _ answer (fun j mem => (kept j mem).trans
        ((by simp [put_apply] : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], _ = _) j mem)) ?_
    simpa only [put_apply, Nat.reduceEqDiff, ↓reduceIte, lowX, lowY]
      using low
  · simp only [a, decide_false, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at answer ⊢
    refine sequenceCompare true helpers _room (lowX ▸ small sequence.toNat) (lowY ▸ small v.toNat)
      rfl rfl one fun kept low => done _ answer (fun j mem => (kept j mem).trans
        ((by simp [put_apply] : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], _ = _) j mem)) ?_
    simpa only [put_apply, Nat.reduceEqDiff, ↓reduceIte, lowX, lowY]
      using low

/-- The function returns the answer of the reference. -/
theorem sequenceBody (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551608#64) (user : back.toNat < 2 ^ 47)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (checker : r 7 = obj) (from_ : r 6 = num)
    (reads : TimelockReads p m obj tx rows num i version lock sequence v)
    (one : Clear (spots sp timelockSlots) obj 40) (two : Clear (spots sp timelockSlots) tx 56)
    (three : Clear (spots sp timelockSlots) (rows + word (104 * i) + 72#64) 4)
    (four : Clear (spots sp timelockSlots) num 8) :
    CheckedArrives p ⟨coreAMD64CheckSequenceBase, r, f, m, fs⟩
      (TimelockDone sp fs back r m (sequenceAnswer version sequence v)) := by
  have linked := (helpers .sequence).1
  have ex := (helpers .sequence).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreAMD64CheckSequenceBase = coreAMD64CheckSequenceBase + 0 by decide]
  have o8 : UserSpan p.readable (obj + 8#64) 8 := reads.objRead.field 8 8 (by decide)
  x86_steps 1 linked ex room [top, checker, from_, reads.txAt, guardAt]
  have keep : Changes (spots sp timelockSlots) m
      (storeLE 8 m (sp + 18446744073709551592#64) guard) := by spot_changes
  have saved := StackReads.eight m (sp + 18446744073709551592#64) guard
  have guardAt' := (StackReads.foreign (m := m) (k := 8) (v := guard) awayGuard
    18446744073709551592#64 (by decide)).trans guardAt
  have link' : readLE (storeLE 8 m (sp + 18446744073709551592#64) guard)
      (sp + 18446744073709551608#64) 8 = back := by x86_norm [link]
  have reads' := reads.changes keep one two three four
  have helpers' := helpers.changes keep (room.spots (by decide))
  generalize storeLE 8 m (sp + 18446744073709551592#64) guard = heap at *
  have t48 : UserSpan p.readable (tx + 48#64) 4 := reads.txRead.field 48 4 (by decide)
  have done {g : Nat → Word} {h : Flags} (bit : Bool)
      (same : sequenceAnswer version sequence v = bit)
      (kept : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], g j = put r 4 (sp + 18446744073709551584#64) j)
      (answer : (g 1).truncate 8 = if bit then 1#8 else 0#8) :
      CheckedArrives p ⟨coreAMD64CheckSequenceBase + 104, g, h, heap, fs⟩
        (TimelockDone sp fs back r m (sequenceAnswer version sequence v)) := by
    rw [same]
    refine sequenceLeave helpers' room (kept 4 (by simp)) user link' saved guardAt' readGuard keep
      (fun j mem other => ?_) answer
    refine (kept j ?_).trans (by rw [put_apply, ite_eq_right other])
    exact (by decide : ∀ j ∈ calleeSaved, j ∈ [3, 4, 5, 12, 13, 14, 15]) j mem
  have t0 : UserSpan p.readable tx 8 := by simpa using reads.txRead.field 0 8 (by decide)
  have o20 : UserSpan p.readable (obj + 20#64) 4 := reads.objRead.field 20 4 (by decide)
  have old : (decide ((BitVec.zeroExtend 64 version).toNat <
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) ||
      BitVec.zeroExtend 64 version == BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) =
      decide (version.toNat < 2) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq,
      ← BitVec.toNat_inj, show (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 by decide]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := version.isLt
    omega
  x86_steps 1 linked ex room [top, checker, from_, reads'.versionAt, old]
  by_cases a : version.toNat < 2
  · simp only [a, decide_true, ↓reduceIte]
    exact done false (by simp [sequenceAnswer, a]) (by simp [put_apply]) (by simp [put_apply])
  simp only [a, decide_false, Bool.false_eq_true, ↓reduceIte]
  have sign : decide ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE heap
      (rows + (word (104 * i) + 72#64)) 4)) : Word)).toInt < 0) = sequence.msb := by
    rw [← BitVec.add_assoc, reads'.sequenceAt, BitVec.msb_eq_toInt]
    simp
  x86_steps 1 linked ex room [top, checker, from_, reads'.index, reads'.rowsAt,
    timelock_row rows reads.small, sign]
  refine ⟨by simpa only [BitVec.add_assoc] using reads.rowRead, ?_⟩
  by_cases b : sequence.msb = true
  · simp only [b, ↓reduceIte]
    exact done false (by simp [sequenceAnswer, b]) (by simp [put_apply]) (by simp [put_apply])
  simp only [b, Bool.false_eq_true, ↓reduceIte]
  refine sequenceRest helpers' room reads' (by omega) (by simpa using b) ?_ ?_ rfl
    fun bit same kept => done bit same fun j mem => (kept j mem).trans
      ((by simp [put_apply] : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], _ = _) j mem)
  · simp only [put_apply]
    exact from_
  · simp only [put_apply, ite_true]
    rw [← BitVec.add_assoc, reads'.sequenceAt]

end BtcLean.Impl.ISA.X86.Interpreter
