import BtcLean.Impl.ISA.X86.SigOpIncrement
import BtcLean.Impl.ISA.Core.Storage

/-!
  # The x86-64 signature counter end test

  The first comparison uses the size loaded at entry. Subsequent
  comparisons reload it from the prevector. Both storage modes
  determine the same end pointer throughout the scan.

  Checked claims:
  * The linked loop calls the reader only with a live iterator.
  * Testing the updated iterator retains the new previous opcode,
    the count and the loop registers.
-/

namespace BtcLean.Impl.ISA.X86.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)

set_option maxRecDepth 8192

variable {p stop base sp fs : Word} {m : Memory} {op prev : UInt8} {acc : Nat}
  {r initial : Nat → Word} {accurate : Bool}

/-- At a live cursor the reader receives the computed end. Otherwise
the counter goes directly to its guard check. -/
def Tested (base sp fs : Word) (initial : Nat → Word) (accurate : Bool)
    (m : Memory) (p stop : Word) (prev : UInt8) (acc : Nat) (t : State) : Prop :=
  t.pc = (if p.toNat < stop.toNat then base + 88 else base + 163) ∧
    Held sp initial accurate t.regs ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 6 = stop ∧
    t.regs 5 = word prev.toNat ∧ t.regs 3 = zx (word acc)

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem leTest (x y : Word) :
    (decide (x.toNat < y.toNat) || x == y) = decide (x.toNat ≤ y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [← BitVec.toNat_inj]
  omega

private theorem reverseTest (x y a b : Word) :
    (if !decide (x.toNat < y.toNat) then a else b) =
      (if x.toNat < y.toNat then b else a) := by
  by_cases h : x.toNat < y.toNat <;> simp [h]

/-- The length test computes the end of either form of storage and
reaches the reader setup or the guard check according to the cursor. -/
theorem first (f : Flags) (hm : Mapped base coreAMD64SigOps m)
    (keep : Held sp initial accurate r) (last : EndAt m (initial 7) stop)
    (size : r 6 = zx (readLE m (initial 7 + 28) 4)) (pos : r 2 = p)
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc)) :
    Arrives ⟨base + 144, r, f, m, fs⟩ (Tested base sp fs initial accurate m p stop prev acc) := by
  have obj := keep.2.2.2.1
  obtain ⟨data, n, header, bound, endAt⟩ := last
  x86_block hm
  rw [leTest, size]
  change Arrives ⟨if decide ((zx (zx (readLE m (initial 7 + 28) 4))).toNat ≤ (28 : Word).toNat)
      then _ else _, _, _, _, _⟩ _
  rw [again]
  rcases header with ⟨load, small, rfl⟩ | ⟨load, ptr⟩
  · have le : (word n).toNat ≤ (28 : Word).toNat := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact small
    rw [load, zeroWord (by omega), ite_eq_left (decide_eq_true le)]
    x86_block hm
    rw [size, load, obj, pos]
    unfold zx
    rw [GetOp.low (by omega), BitVec.add_comm (word n), endAt, reverseTest]
    exact ⟨_, .refl, rfl, keep, rfl, rfl, rfl, old, count⟩
  · obtain ⟨large, exactLen⟩ := externalZ bound
    rw [load, zeroWord (by omega), ite_eq_right (fun h => (Nat.not_le.mpr large)
      (of_decide_eq_true h))]
    x86_block hm
    simp only [zeroAdd, addZero, obj, ptr, size, load, zeroWord (by omega : n + 29 < 2 ^ 32), pos]
    unfold sx zx at exactLen
    rw [exactLen, BitVec.add_comm (word n), endAt]
    simp only [decide_eq_true_eq]
    exact ⟨_, .refl, rfl, keep, rfl, rfl, rfl, old, count⟩

/-- After a successful read, reloading the size and iterator tests the
new cursor and copies the current opcode into the previous slot. -/
theorem next (f : Flags) (hm : Mapped base coreAMD64SigOps m)
    (keep : Held sp initial accurate r) (last : EndAt m (initial 7) stop)
    (pos : readLE m (sp + 16) 8 = p)
    (code : r 0 = word op.toNat) (count : r 3 = zx (word acc)) :
    Arrives ⟨base + 133, r, f, m, fs⟩ (Tested base sp fs initial accurate m p stop op acc) := by
  x86_block hm 144
  simp only [zeroAdd, keep.1, keep.2.2.2.1, code, GetOp.low
    (by have := op.toNat_lt; omega : op.toNat < 2 ^ 32)]
  refine first _ hm ?_ last ?_ ?_ ?_ ?_
  · exact keep
  · rfl
  · exact pos
  · rfl
  · exact count

end BtcLean.Impl.ISA.X86.SigOps
