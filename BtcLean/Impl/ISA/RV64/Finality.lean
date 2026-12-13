import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.RV64.FinalityDecode
import BtcLean.Impl.Btcd.RiscV.Proof

/-!
  # One block proof for both btcd finality layouts

  All offsets are relative to the mapped function. The join points are the
  sequence loop header, the common epoch adjustment and the cutoff comparison.
  The decreasing quantity in the loop is the number of remaining inputs.

  Checked claims:
  * At either address, the decoded function returns the transaction's absolute
    lock-time verdict, preserves the caller's registers outside the write set
    and changes memory only by the argument spill.
-/

set_option maxRecDepth 8192

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.FinalityImages

variable {base : Word}

private theorem kept_write (initial r : Nat → Word) (d : Nat) (v : Word)
    (hd : d = 0 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 13)
    (hk : Kept initial r) : Kept initial (put r d v) := by
  rcases hd with rfl | hd
  · exact hk
  intro j h5 h6 h7 h8 h9 h10 h13
  have ne : j ≠ d := by omega
  simpa [put_apply, ne] using hk j h5 h6 h7 h8 h9 h10 h13

local macro "preserve_regs" : tactic =>
  `(tactic|
    (repeat' apply kept_write _ _ _ _ (by decide)
     assumption))

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

private theorem kept_ra {initial current : Nat → Word} (h : Kept initial current) :
    current 1 = initial 1 :=
  h 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem loop (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Text.Mapped base btcdRV64 m) (hk : Kept initial r) (hr : initial 1 &&& ~~~1 = initial 1)
    (hi : 0 ≤ (r 7).toInt)
    (hlen : (r 5).toInt = (r 7).toInt + (xs.length : Int))
    (slots : Slots m (r 6) xs) :
    Finishes ⟨base + 128, r, m⟩ (Returned initial m (scanSequences xs).2) := by
  induction xs generalizing r with
  | nil =>
    have stop : (r 5).toInt ≤ (r 7).toInt := by simpa using hlen.le
    rv_block hm
    simp only [stop, decide_true, ite_true]
    rv_block hm
    have ra := kept_ra hk
    refine ⟨?_, rfl, rfl, kept_write _ _ 10 _ (by decide) hk⟩
    simpa only [ra, addZero] using hr
  | cons x xs ih =>
    have live : (r 7).toInt < (r 5).toInt := by simp at hlen; omega
    rv_block hm
    simp only [not_le.mpr live, decide_false, Bool.false_eq_true, ite_false]
    rv_block hm
    obtain ⟨seqEq, tail⟩ := slots
    rw [seqEq]
    change Finishes ⟨(if x.zeroExtend 64 == 0xffffffff then _ else _), _, _⟩ _
    by_cases final : x = 0xffffffff
    · subst x
      simp only [show ((0xffffffff : BitVec 32).zeroExtend 64 == (0xffffffff : Word)) = true
        from rfl, ite_true]
      rv_block hm 128
      rw [scanSequences, ite_eq_left rfl]
      apply ih
      · preserve_regs
      · change 0 ≤ (r 7 + 1).toInt
        have := (rangeIndex_progress (r 7) (r 5) hi live).1
        omega
      · change (r 5).toInt = (r 7 + 1).toInt + _
        have := (rangeIndex_progress (r 7) (r 5) hi live).1
        simp at hlen
        omega
      · exact tail
    · have ne : (x.zeroExtend 64 == (0xffffffff : Word)) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro eq
        apply final
        have h := congrArg (BitVec.truncate 32) eq
        change (x.setWidth 64).setWidth 32 = 0xffffffff at h
        simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
          BitVec.setWidth_eq] using h
      simp only [ne, Bool.false_eq_true, ite_false]
      rv_block hm
      have ra := kept_ra hk
      refine ⟨?_, ?_, rfl, ?_⟩
      · simpa only [ra, addZero] using hr
      · rw [scanSequences, ite_eq_right final]
        rfl
      · dsimp only
        preserve_regs

private theorem compareCutoff (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Text.Mapped base btcdRV64 m) (hk : Kept initial r) (hr : initial 1 &&& ~~~1 = initial 1)
    (hlen : (readLE m (r 5 + 16) 8).toInt = (xs.length : Int))
    (slots : Slots m (readLE m (r 5 + 8) 8) xs) :
    Finishes ⟨base + 92, r, m⟩ (Returned initial m
      (if (r 6).toInt < (r 7).toInt then true else (scanSequences xs).2)) := by
  rv_block hm
  by_cases passed : (r 6).toInt < (r 7).toInt
  · simp only [passed, decide_true, ite_true]
    rv_block hm
    have ra := kept_ra hk
    exact ⟨ra ▸ hr, rfl, rfl, kept_write _ _ 10 _ (by decide) hk⟩
  · simp only [passed, decide_false, Bool.false_eq_true, ite_false]
    rv_block hm
    apply loop xs
    · exact hm
    · preserve_regs
    · exact hr
    · change 0 ≤ (0 : Word).toInt
      decide
    · change (readLE m (r 5 + 16) 8).toInt = (0 : Word).toInt + _
      simpa only [Int.zero_add, show (0 : Word).toInt = 0 from rfl] using hlen
    · exact slots

private theorem epochBlock (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Text.Mapped base btcdRV64 m) (hk : Kept initial r) (hr : initial 1 &&& ~~~1 = initial 1)
    (hlen : (readLE m (r 5 + 16) 8).toInt = (xs.length : Int))
    (slots : Slots m (readLE m (r 5 + 8) 8) xs) :
    Finishes ⟨base + 78, r, m⟩ (Returned initial m
      (if (r 6).toInt < ((-62135596800 : Word) + r 13).toInt then true
       else (scanSequences xs).2)) := by
  rv_block hm 92
  exact compareCutoff xs _ _ _ hm (by preserve_regs) hr hlen slots

private theorem timeBlock (xs : List (BitVec 32)) (r initial : Nat → Word) (m : Memory)
    (hm : Text.Mapped base btcdRV64 m) (hk : Kept initial r) (hr : initial 1 &&& ~~~1 = initial 1)
    (hlen : (readLE m (r 5 + 16) 8).toInt = (xs.length : Int))
    (slots : Slots m (readLE m (r 5 + 8) 8) xs) :
    Finishes ⟨base + 40, r, m⟩ (Returned initial m
      (if (r 6).toInt < (unixSecondsOfWords (r 12) (r 13)).toInt then true
       else (scanSequences xs).2)) := by
  rv_block hm
  by_cases noMono : r 12 &&& (0x8000000000000000 : Word) = 0
  · have flag : (r 12 &&& ((-1 : Word) <<< 63) == 0) = true :=
      beq_iff_eq.mpr noMono
    rw [flag, ite_eq_left rfl, unixSecondsOfWords, ite_eq_left noMono]
    exact epochBlock xs _ _ _ hm (by preserve_regs) hr hlen slots
  · have flag : (r 12 &&& ((-1 : Word) <<< 63) == 0) = false :=
      beq_eq_false_iff_ne.mpr noMono
    rw [flag, ite_eq_right (by decide : false ≠ true), unixSecondsOfWords, ite_eq_right noMono]
    rv_block hm 78
    exact epochBlock xs _ _ _ hm (by preserve_regs) hr hlen slots

/-- Starting at the symbol with the represented Go heap, the machine reaches the
return address with the shared word-level verdict and exactly the entry spill. -/
theorem executesFinality (base : Word) (r : Nat → Word) (m : Memory)
    (lock : BitVec 32) (xs : List (BitVec 32))
    (mapped : Text.Mapped base btcdRV64 m) (apart : Apart (r 2 + 40) base btcdRV64.size)
    (heap : Heap m (r 2 + 40) (r 10) lock xs) (hr : r 1 &&& ~~~1 = r 1) :
    Finishes ⟨base, r, m⟩ (Returned r (store64 m (r 2 + 40) (r 14))
      (finality lock ((r 11).truncate 32) (unixSecondsOfWords (r 12) (r 13)) xs)) := by
  have hm := mapped.afterStore 8 (r 14) apart
  have hlen := heap.lenField.after (r 14)
  have hdata := heap.dataField.after (r 14)
  have hcount := heap.length_eq
  have hslots := heap.inputs.after (r 14)
  have hk : Kept r r := fun _ _ _ _ _ _ _ _ => rfl
  have hnat : (lock.zeroExtend 64).toNat = lock.toNat :=
    BitVec.toNat_setWidth_of_le (by decide)
  have widen : BitVec.ofInt 64 (lock.toNat : Int) = lock.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, hnat]
    exact Nat.mod_eq_of_lt (by have := lock.isLt; omega)
  rw [← BitVec.add_zero base]
  rv_block mapped
  rv_block hm
  rw [heap.wrapper.after (r 14)]
  rw [heap.lockTime.after (r 14)]
  unfold finality
  by_cases zero : lock = 0
  · subst lock
    rw [ite_eq_left rfl, ite_eq_left (by decide)]
    rv_block hm
    refine ⟨hr, rfl, rfl, ?_⟩
    dsimp only
    preserve_regs
  · have nz : (lock.zeroExtend 64 == (0 : Word)) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      have := congrArg BitVec.toNat eq
      rw [hnat] at this
      exact zero (BitVec.eq_of_toNat_eq this)
    rw [nz, ite_eq_right (by decide : false ≠ true), ite_eq_right zero, widen]
    rv_block hm
    change Finishes ⟨(if decide (500000000 ≤ (lock.zeroExtend 64).toNat) then _ else _), _, _⟩ _
    rw [hnat]
    by_cases low : (lock.toNat : Int) < 500000000
    · have lt : ¬ 500000000 ≤ lock.toNat := by omega
      rw [ite_eq_left low, decide_eq_false lt, ite_eq_right (by decide : false ≠ true)]
      rv_block hm
      apply compareCutoff xs
      · exact hm
      · preserve_regs
      · exact hr
      · exact hlen ▸ hcount
      · exact hdata ▸ hslots
    · have ge : 500000000 ≤ lock.toNat := by omega
      rw [ite_eq_right low, decide_eq_true ge, ite_eq_left rfl]
      apply timeBlock xs
      · exact hm
      · preserve_regs
      · exact hr
      · exact hlen ▸ hcount
      · exact hdata ▸ hslots

/-- The finality contract for a particular address and sequence of linked bytes. -/
def FinalityAt (addr : Word) (code : Array (BitVec 8)) : Prop :=
  ∀ (body : TxBody) (ctx : TxContext) (clock : LockTimeClock)
    (r : Nat → Word) (m : Memory),
    Text.Mapped addr code m → Apart (r 2 + 40) addr code.size →
    Heap m (r 2 + 40) (r 10) body.lockTime.toBitVec (body.inputs.val.map (·.sequence.toBitVec)) →
    r 1 &&& ~~~1 = r 1 →
    ((r 11).truncate 32).toInt = (ctx.height : Int) →
    (unixSecondsOfWords (r 12) (r 13)).toInt = (ctx.timeFor clock : Int) →
    Finishes ⟨addr, r, m⟩ (Returned r (store64 m (r 2 + 40) (r 14))
      (body.isLockTimeSatisfied clock ctx))

/-- For any load address, the linked instructions return the absolute lock-time
verdict on every represented call and only write the eight-byte spill. -/
theorem returns_isLockTimeSatisfied (addr : Word) : FinalityAt addr btcdRV64 := by
  intro body ctx clock r m mapped apart heap ra heightRep timeRep
  rw [← finality_eq_isLockTimeSatisfied body ctx clock _ _ heightRep timeRep]
  exact executesFinality addr r m _ _ mapped apart heap ra

/-- The v0.26.0 and fork layouts both satisfy the full finality contract. -/
theorem both_layouts : FinalityAt entry image ∧ FinalityAt btcdRV64Entry btcdRV64 := by
  rw [← same_finality_bytes.1]
  exact ⟨returns_isLockTimeSatisfied entry, returns_isLockTimeSatisfied btcdRV64Entry⟩

end BtcLean.Impl.ISA.RV64
