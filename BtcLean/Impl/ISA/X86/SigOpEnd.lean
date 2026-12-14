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
  * With a map the storage, cursor and control transfers are checked.
-/

namespace BtcLean.Impl.ISA.X86.SigOps

open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)
open BtcLean.Impl.ISA.RV64 (Permissions)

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

/-- Both storage modes give the same end test as the Lean range.
A supplied map checks the pointer load on the external-storage path. -/
theorem firstWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64SigOps.size))
    (read : Need mode (fun a => UserSpan a.readable (initial 7) 8))
    (f : Flags) (hm : Mapped base coreAMD64SigOps m)
    (keep : Held sp initial accurate r) (last : EndAt m (initial 7) stop)
    (size : r 6 = zx (readLE m (initial 7 + 28) 4)) (pos : r 2 = p)
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc)) :
    ArrivesWith mode ⟨base + 144, r, f, m, fs⟩
      (Tested base sp fs initial accurate m p stop prev acc) := by
  have obj := keep.2.2.2.1
  obtain ⟨data, n, header, bound, endAt⟩ := last
  x86_block hm
  rw [leTest, size]
  change ArrivesWith mode ⟨if decide
      ((zx (zx (readLE m (initial 7 + 28) 4))).toNat ≤ (28 : Word).toNat)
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
    refine ArrivesWith.refl ?_ ⟨rfl, keep, rfl, rfl, rfl, old, count⟩
    intro a h
    dsimp only
    split
    · exact ((ex a h).2 88 (by decide +kernel)).1
    · exact ((ex a h).2 163 (by decide +kernel)).1
  · obtain ⟨large, exactLen⟩ := externalZ bound
    rw [load, zeroWord (by omega), ite_eq_right (fun h => (Nat.not_le.mpr large)
      (of_decide_eq_true h))]
    x86_block hm
    simp only [zeroAdd, addZero, obj, ptr, size, load, zeroWord (by omega : n + 29 < 2 ^ 32), pos]
    refine ⟨read, ?_⟩
    unfold sx zx at exactLen
    rw [exactLen, BitVec.add_comm (word n), endAt]
    simp only [decide_eq_true_eq]
    refine ArrivesWith.refl ?_ ⟨rfl, keep, rfl, rfl, rfl, old, count⟩
    intro a h
    dsimp only
    split
    · exact ((ex a h).2 88 (by decide +kernel)).1
    · exact ((ex a h).2 163 (by decide +kernel)).1

/-- The length test computes the end of either form of storage and
reaches the reader setup or the guard check according to the cursor. -/
theorem first (f : Flags) (hm : Mapped base coreAMD64SigOps m)
    (keep : Held sp initial accurate r) (last : EndAt m (initial 7) stop)
    (size : r 6 = zx (readLE m (initial 7 + 28) 4)) (pos : r 2 = p)
    (old : r 5 = word prev.toNat) (count : r 3 = zx (word acc)) :
    Arrives ⟨base + 144, r, f, m, fs⟩ (Tested base sp fs initial accurate m p stop prev acc) :=
  firstWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    f hm keep last size pos old count

/-- Reloading the cursor and prevector size checks both fields
and tests the remaining input against the end pointer. -/
theorem nextWithAccess {mode : Option Permissions}
    (ex : Need mode (fun a => UserSpan a.executable base coreAMD64SigOps.size))
    (read : Need mode (fun a => UserSpan a.readable (initial 7) 8 ∧
      UserSpan a.readable (initial 7 + 28) 4 ∧ UserSpan a.readable (sp + 16) 8))
    (f : Flags) (hm : Mapped base coreAMD64SigOps m)
    (keep : Held sp initial accurate r) (last : EndAt m (initial 7) stop)
    (pos : readLE m (sp + 16) 8 = p)
    (code : r 0 = word op.toNat) (count : r 3 = zx (word acc)) :
    ArrivesWith mode ⟨base + 133, r, f, m, fs⟩
      (Tested base sp fs initial accurate m p stop op acc) := by
  x86_block hm 144
  simp only [zeroAdd, keep.1, keep.2.2.2.1, code, GetOp.low
    (by have := op.toNat_lt; omega : op.toNat < 2 ^ 32)]
  refine ⟨fun a h => (read a h).2.1, fun a h => (read a h).2.2, ?_⟩
  refine firstWithAccess ex (fun a h => (read a h).1) _ hm ?_ last ?_ ?_ ?_ ?_
  · exact keep
  · rfl
  · exact pos
  · rfl
  · exact count

/-- After a successful read, reloading the size and iterator tests the
new cursor and copies the current opcode into the previous slot. -/
theorem next (f : Flags) (hm : Mapped base coreAMD64SigOps m)
    (keep : Held sp initial accurate r) (last : EndAt m (initial 7) stop)
    (pos : readLE m (sp + 16) 8 = p)
    (code : r 0 = word op.toNat) (count : r 3 = zx (word acc)) :
    Arrives ⟨base + 133, r, f, m, fs⟩ (Tested base sp fs initial accurate m p stop op acc) :=
  nextWithAccess (mode := none) (by simp [Need]) (by simp [Need])
    f hm keep last pos code count

end BtcLean.Impl.ISA.X86.SigOps
