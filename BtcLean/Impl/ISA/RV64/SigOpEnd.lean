import BtcLean.Impl.ISA.RV64.SigOpIncrement
import BtcLean.Impl.ISA.Core.Storage

/-!
  # The RV64 signature counter end test

  The first comparison uses the size loaded at entry. Subsequent
  comparisons reload it from the prevector. Both storage modes
  determine the same end pointer throughout the scan.

  Checked claims:
  * The linked loop calls the reader only with a live iterator.
  * Testing the updated iterator retains the new previous opcode,
    the count and the loop registers.
-/

namespace BtcLean.Impl.ISA.RV64.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)

set_option maxRecDepth 8192

variable {p stop base sp guard : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- At a live cursor the reader receives the computed end. Otherwise
the counter goes directly to its guard check. -/
def Tested (base sp guard : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (p stop : Word) (prev : UInt8) (acc : Nat) (t : State) : Prop :=
  t.pc = (if p.toNat < stop.toNat then base + 94 else base + 148) ∧
    Held sp guard initial accurate t.regs ∧ t.mem = m ∧ t.regs 11 = stop ∧
    t.regs 18 = word prev.toNat ∧ t.regs 9 = sx (word acc)

private theorem lowBits (x : Word) : x <<< 32 >>> 32 = zx x := by
  unfold zx
  bv_decide

private theorem reverseTest (x y a b : Word) :
    (if decide (x.toNat ≤ y.toNat) then a else b) =
      (if y.toNat < x.toNat then b else a) := by
  simp only [decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

private theorem select (r : Nat → Word) (hm : Mapped base coreRV64SigOps m)
    (keep : Held sp guard initial accurate r) (last : EndAt m (initial 10) stop)
    (size : r 15 = sx (readLE m (initial 10 + 28) 4)) (pos : r 13 = p)
    (old : r 18 = word prev.toNat) (count : r 9 = sx (word acc)) :
    Arrives ⟨if (28 : Word).toNat < (sx (readLE m (initial 10 + 28) 4)).toNat then
        base + 136 else base + 82, r, m⟩
      (Tested base sp guard initial accurate m p stop prev acc) := by
  rw [← size]
  have obj := keep.2.2.2.2.2.2.2.2.1
  obtain ⟨data, n, header, bound, endAt⟩ := last
  rcases header with ⟨load, small, rfl⟩ | ⟨load, ptr⟩
  · have eq : r 15 = word n := by rw [size, load]; exact extend_small bound
    have le : (r 15).toNat ≤ (28 : Word).toNat := by
      rw [eq, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact small
    rw [ite_eq_right (Nat.not_lt_of_ge le)]
    rv_block hm
    rw [obj, eq, lowBits, zeroWord (by omega), endAt, pos, reverseTest]
    exact ⟨_, .refl, rfl, keep, rfl, rfl, old, count⟩
  · obtain ⟨large, exactLen⟩ := externalS bound
    rw [load] at size
    rw [ite_eq_left (size ▸ large : (28 : Word).toNat < (r 15).toNat)]
    rv_block hm
    rw [obj, ptr, size, pos]
    unfold sx at exactLen
    rw [exactLen, endAt]
    simp only [decide_eq_true_eq]
    exact ⟨_, .refl, rfl, keep, rfl, rfl, old, count⟩

/-- The first length test computes the end of either form of storage
and reaches the reader setup or the guard check according to the cursor. -/
theorem first (hm : Mapped base coreRV64SigOps m)
    (keep : Held sp guard initial accurate r) (last : EndAt m (initial 10) stop)
    (size : r 15 = sx (readLE m (initial 10 + 28) 4)) (pos : r 13 = p)
    (old : r 18 = word prev.toNat) (count : r 9 = sx (word acc)) :
    Arrives ⟨base + 78, r, m⟩ (Tested base sp guard initial accurate m p stop prev acc) := by
  rv_block hm
  rw [keep.2.2.2.2.1, size]
  simp only [decide_eq_true_eq]
  exact select r hm keep last size pos old count

/-- After a successful read, reloading the size and iterator tests
the new cursor and copies the current opcode into the previous slot. -/
theorem next (hm : Mapped base coreRV64SigOps m)
    (keep : Held sp guard initial accurate r) (last : EndAt m (initial 10) stop)
    (pos : readLE m (sp + 16) 8 = p)
    (code : r 14 = word op.toNat) (count : r 9 = sx (word acc)) :
    Arrives ⟨base + 124, r, m⟩ (Tested base sp guard initial accurate m p stop op acc) := by
  rv_block hm
  rw [keep.1, keep.2.2.2.2.2.2.2.2.1, keep.2.2.2.2.1, reverseTest]
  refine select _ hm ?_ last ?_ ?_ ?_ ?_
  · exact keep
  · rfl
  · exact pos
  · exact code
  · exact count

end BtcLean.Impl.ISA.RV64.SigOps
