import BtcLean.Impl.ISA.Spend.TimelockRule
import BtcLean.Impl.ISA.X86.InterpreterTimelockReads

/-!
  # Core's CheckLockTime on x86-64

  Checked claims:
  * `lockTimeBody`: the function returns the answer of the reference and
    changes only its own stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (lockTimeAnswer)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The stack slots of the two checks. -/
def timelockSlots : List (Word × Nat) := [(18446744073709551584#64, 32)]

/-- A timelock check has returned `bit` to `back`. -/
def TimelockDone (sp fs back : Word) (r : Nat → Word) (m : Memory) (bit : Bool) (t : State) :
    Prop :=
  t.pc = back ∧ t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.fsBase = fs ∧
    Changes (spots sp timelockSlots) m t.mem ∧ (t.regs 0).truncate 8 = if bit then 1#8 else 0#8

variable {p : Permissions} {m base : Memory} {fs sp obj num tx rows back guard : Word}
  {r g : Nat → Word} {f : Flags} {i : Nat} {version lock sequence : BitVec 32} {v : Int}
  {bit : Bool}

/-- An instruction that stores a condition replaces the low byte. -/
theorem setcc_low (x : Word) (b : Bool) :
    (x &&& ~~~255#64 ||| if b = true then 1#64 else 0#64).truncate 8 =
      if b then 1#8 else 0#8 := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> bv_decide

/-- The epilogue returns the low byte of RDX. -/
private theorem lockTimeLeave (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551584#64) (user : back.toNat < 2 ^ 47)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (saved : readLE m (sp + 18446744073709551592#64) 8 = guard)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (keep : Changes (spots sp timelockSlots) base m) (kept : ∀ j ∈ calleeSaved, j ≠ 4 → r j = g j)
    (answer : (r 2).truncate 8 = if bit then 1#8 else 0#8) :
    CheckedArrives p ⟨coreAMD64CheckLockTimeBase + 55, r, f, m, fs⟩
      (TimelockDone sp fs back g base bit) := by
  have linked := (helpers .lockTime).1
  have ex := (helpers .lockTime).2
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

/-- The 32-bit comparison with the final sequence. -/
private theorem final_test (s : BitVec 32) : (!BitVec.zeroExtend 64 s ==
    BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64)) = (s != 4294967295#32) := by
  bv_decide

/-- Both values are of the same kind. The code compares the operand with the
lock time and tests the sequence. -/
private theorem lockTimeRest {Q : State → Prop} (helpers : StackHelpers p m)
    (_room : StackRoom p 65760 1856 0 sp)
    (reads : TimelockReads p m obj tx rows num i version lock sequence v)
    (kind : (decide (lock.toNat ≤ 499999999) == decide (v ≤ 499999999)) = true)
    (six : r 6 = tx) (seven : r 7 = obj) (one : r 1 = BitVec.ofInt 64 v)
    (zero : r 0 = lock.zeroExtend 64)
    (done : ∀ {g : Nat → Word} {h : Flags} (bit : Bool), lockTimeAnswer lock sequence v = bit →
      (∀ j ∈ [3, 4, 5, 12, 13, 14, 15], g j = r j) →
      (g 2).truncate 8 = (if bit then 1#8 else 0#8) →
      CheckedArrives p ⟨coreAMD64CheckLockTimeBase + 55, g, h, m, fs⟩ Q) :
    CheckedArrives p ⟨coreAMD64CheckLockTimeBase + 89, r, f, m, fs⟩ Q := by
  have linked := (helpers .lockTime).1
  have ex := (helpers .lockTime).2
  simp only [Helper.base, Helper.image] at linked ex
  have o20 : UserSpan p.readable (obj + 20#64) 4 := reads.objRead.field 20 4 (by decide)
  have t0 : UserSpan p.readable tx 8 := by simpa using reads.txRead.field 0 8 (by decide)
  have cond : decide ((BitVec.zeroExtend 64 lock).toInt < (BitVec.ofInt 64 v).toInt) =
      decide ((lock.toNat : Int) < v) := by rw [reads.signed, zeroExtend_signed]
  have final : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE m
      (rows + (word (104 * i) + 72#64)) 4)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64)) =
      (sequence != 4294967295#32) := by
    rw [← BitVec.add_assoc, reads.sequenceAt]
    exact final_test sequence
  x86_steps 1 linked ex _room [six, seven, one, zero, cond]
  by_cases c : (lock.toNat : Int) < v
  · simp only [c, decide_true, ↓reduceIte]
    exact done false (by simp [lockTimeAnswer, c]) (by simp [put_apply]) (by simp [put_apply])
  · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex _room [six, seven, one, zero, reads.index, reads.rowsAt,
      timelock_row rows reads.small]
    refine ⟨by simpa only [BitVec.add_assoc] using reads.rowRead,
      done (sequence != 4294967295#32) (by rw [lockTimeAnswer, kind, decide_eq_true (by omega)]
                                           rfl) (by simp [put_apply]) ?_⟩
    simp only [put_apply, ↓reduceIte, final]
    exact setcc_low _ _

/-- The function returns the answer of the reference. -/
theorem lockTimeBody (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551608#64) (user : back.toNat < 2 ^ 47)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (checker : r 7 = obj) (from_ : r 6 = num)
    (reads : TimelockReads p m obj tx rows num i version lock sequence v)
    (one : Clear (spots sp timelockSlots) obj 40) (two : Clear (spots sp timelockSlots) tx 56)
    (three : Clear (spots sp timelockSlots) (rows + word (104 * i) + 72#64) 4)
    (four : Clear (spots sp timelockSlots) num 8) :
    CheckedArrives p ⟨coreAMD64CheckLockTimeBase, r, f, m, fs⟩
      (TimelockDone sp fs back r m (lockTimeAnswer lock sequence v)) := by
  have linked := (helpers .lockTime).1
  have ex := (helpers .lockTime).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreAMD64CheckLockTimeBase = coreAMD64CheckLockTimeBase + 0 by decide]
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
  have t52 : UserSpan p.readable (tx + 52#64) 4 := reads.txRead.field 52 4 (by decide)
  have nr := reads.numRead
  have signed := reads.signed
  have limit : (BitVec.zeroExtend 64 (BitVec.truncate 32 499999999#64)).toNat = 499999999 := by
    decide
  have cond1 : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      lock))).toNat < (BitVec.zeroExtend 64 (BitVec.truncate 32 499999999#64)).toNat) ||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 lock)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 499999999#64)) =
      decide (lock.toNat ≤ 499999999) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, beq_iff_eq,
      ← BitVec.toNat_inj, limit]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := lock.isLt
    omega
  have cond2 : decide ((BitVec.ofInt 64 v).toInt ≤ (499999999#64).toInt) =
      decide (v ≤ 499999999) := by rw [signed]; rfl
  have done {g : Nat → Word} {h : Flags} (bit : Bool) (same : lockTimeAnswer lock sequence v = bit)
      (kept : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], g j = put r 4 (sp + 18446744073709551584#64) j)
      (answer : (g 2).truncate 8 = if bit then 1#8 else 0#8) :
      CheckedArrives p ⟨coreAMD64CheckLockTimeBase + 55, g, h, heap, fs⟩
        (TimelockDone sp fs back r m (lockTimeAnswer lock sequence v)) := by
    rw [same]
    refine lockTimeLeave helpers' room (kept 4 (by simp)) user link' saved guardAt' readGuard keep
      (fun j mem other => ?_) answer
    refine (kept j ?_).trans (by rw [put_apply, ite_eq_right other])
    exact (by decide : ∀ j ∈ calleeSaved, j ∈ [3, 4, 5, 12, 13, 14, 15]) j mem
  x86_steps 1 linked ex room [top, checker, from_, reads'.lockAt, reads'.number, cond1]
  by_cases a : lock.toNat ≤ 499999999 <;> by_cases b : v ≤ 499999999
  · simp only [a, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [cond2, b, decide_true, ↓reduceIte]
    exact lockTimeRest helpers' room reads' (by simp [a, b]) rfl checker rfl rfl
      fun bit same kept => done bit same fun j mem => (kept j mem).trans
        ((by simp [put_apply] : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], _ = _) j mem)
  · simp only [a, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 linked ex room [cond2, b, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact done false (by simp [lockTimeAnswer, a, b]) (by simp [put_apply])
      (by simp [put_apply])
  · simp only [a, decide_false, Bool.not_false, ↓reduceIte]
    x86_steps 1 linked ex room [cond2, b, decide_true, ↓reduceIte]
    exact done false (by simp [lockTimeAnswer, a, b]) (by simp [put_apply])
      (by simp [put_apply])
  · simp only [a, decide_false, Bool.not_false, ↓reduceIte]
    x86_steps 1 linked ex room [cond2, b, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact lockTimeRest helpers' room reads' (by simp [a, b]) rfl checker rfl rfl
      fun bit same kept => done bit same fun j mem => (kept j mem).trans
        ((by simp [put_apply] : ∀ j ∈ [3, 4, 5, 12, 13, 14, 15], _ = _) j mem)

end BtcLean.Impl.ISA.X86.Interpreter
