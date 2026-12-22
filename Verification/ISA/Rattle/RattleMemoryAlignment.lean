import RattleMemoryPrefix
import BtcLean.Impl.ISA.InputAccess
import BtcLean.Impl.Btcd.Finality

/-!
  # Aligned memory and the first RET in btcd finality

  The existing Go heap representation gives the alignment of every
  pointer and field. The entry spill preserves the pointer chain and
  the saved return address. Each loop iteration advances the input
  pointer by eight bytes or returns to that same address.

  Checked claims:
  * Every data access up to the first RET has natural alignment.
  * No earlier instruction calls another function.
  * The first RET reads the original caller address.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.Btcd (rangeIndex_progress)
open BtcLean.Impl.Btcd.RiscV (Heap InputCells Apart store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

private def alignedData (a : Word) (n : Nat) : Prop := a.toNat % n = 0

private theorem fields {m : Memory} {spill cursor : Word} {xs : List (BitVec 32)}
    (h : InputCells m spill cursor xs) : InputAccess alignedData m cursor xs := by
  induction xs generalizing cursor with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨p, slot, seq, next⟩ := h
    exact ⟨slot.1, by rw [slot.2.2]; exact seq.1, ih next⟩

private theorem advance_word (v : Word) : (v + 1) <<< 3 = (v <<< 3) + 8 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_mul]
  rfl

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w

variable {base : Word}

private theorem loop (xs : List (BitVec 32)) (r : Nat → Word) (m : Memory)
    (fs : Word) (f : Flags) (hm : Mapped base btcdAMD64 m)
    (sp : (r 4).toNat % 8 = 0) (hi : 0 ≤ (r 0).toInt)
    (len : (r 2).toInt = (r 0).toInt + (xs.length : Int))
    (access : InputAccess alignedData m (r 1 + (r 0 <<< 3)) xs) :
    PrefixSafe ⟨base + 106, r, f, m, fs⟩ (readLE m (r 4) 8) := by
  induction xs generalizing r f with
  | nil =>
    have stop : (r 2).toInt ≤ (r 0).toInt := by simpa using len.le
    align_x86 hm
    simp only [stop, decide_true, ite_true]
    align_x86 hm
    exact sp
  | cons x xs ih =>
    have live : (r 0).toInt < (r 2).toInt := by simp at len; omega
    align_x86 hm
    simp only [not_le.mpr live, decide_false, Bool.false_eq_true, ite_false]
    align_x86 hm
    simp only [addZero, zeroAdd]
    obtain ⟨ptr, seq, tail⟩ := access
    refine ⟨ptr, seq, ?_⟩
    split
    · align_x86 hm 106
      apply ih
      · exact sp
      · change 0 ≤ (r 0 + 1).toInt
        have := (rangeIndex_progress (r 0) (r 2) hi live).1
        omega
      · change (r 2).toInt = (r 0 + 1).toInt + _
        have := (rangeIndex_progress (r 0) (r 2) hi live).1
        simp at len
        omega
      · change InputAccess alignedData m (r 1 + ((r 0 + 1) <<< 3)) xs
        rw [advance_word, ← BitVec.add_assoc]
        exact tail
    · align_x86 hm
      exact sp

private def Header (m : Memory) (msg : Word) (xs : List (BitVec 32)) : Prop :=
  (msg + 8).toNat % 8 = 0 ∧ (msg + 16).toNat % 8 = 0 ∧
    (readLE m (msg + 16) 8).toInt = (xs.length : Int) ∧
    InputAccess alignedData m (readLE m (msg + 8) 8) xs

private theorem cutoff (xs : List (BitVec 32)) (r : Nat → Word) (m : Memory)
    (fs : Word) (f : Flags) (hm : Mapped base btcdAMD64 m)
    (sp : (r 4).toNat % 8 = 0) (header : Header m (r 2) xs) :
    PrefixSafe ⟨base + 74, r, f, m, fs⟩ (readLE m (r 4) 8) := by
  align_x86 hm
  split
  · align_x86 hm
    exact sp
  · align_x86 hm
    simp only [zeroAdd]
    obtain ⟨data, count, len, inputs⟩ := header
    refine ⟨data, count, ?_⟩
    apply loop xs
    · exact hm
    · exact sp
    · change 0 ≤ (0 : Word).toInt
      decide
    · change (readLE m (r 2 + 16) 8).toInt = (0 : Word).toInt + _
      simpa only [Int.zero_add, show (0 : Word).toInt = 0 from rfl] using len
    · change InputAccess alignedData m (readLE m (r 2 + 8) 8 + 0) xs
      rw [addZero]
      exact inputs

private theorem clock (xs : List (BitVec 32)) (r : Nat → Word) (m : Memory)
    (fs : Word) (f : Flags) (hm : Mapped base btcdAMD64 m)
    (sp : (r 4).toNat % 8 = 0) (header : Header m (r 2) xs) :
    PrefixSafe ⟨base + 30, r, f, m, fs⟩ (readLE m (r 4) 8) := by
  align_x86 hm
  split
  · align_x86 hm 74
    exact cutoff xs _ _ _ _ hm sp header
  · align_x86 hm 74
    exact cutoff xs _ _ _ _ hm sp header

private theorem return_slot (sp : Word) : Apart (sp + 40) sp 8 := by
  have h := Btcd.RiscV.DisjointRead.atOffsets sp (dst := 40) (src := 0)
    (width := 8) (count := 8) (by decide)
  rwa [addZero] at h

private theorem stack {sp : Word} (h : (sp + 40).toNat % 8 = 0) : sp.toNat % 8 = 0 := by
  rw [BitVec.toNat_add, show (40 : Word).toNat = 40 from rfl] at h
  omega

variable {r : Nat → Word} {m : Memory} {fs : Word} {f : Flags}
  {lock : BitVec 32} {xs : List (BitVec 32)}

private theorem at_entry
    (mapped : Mapped base btcdAMD64 m)
    (apart : Apart (r 4 + 40) base btcdAMD64.size)
    (heap : Heap m (r 4 + 40) (r 0) lock xs) :
    PrefixSafe ⟨base, r, f, m, fs⟩ (readLE m (r 4) 8) := by
  have hm := mapped.afterStore 8 (r 6) apart
  have sp := stack heap.spillAligned
  have header : Header (store64 m (r 4 + 40) (r 6)) heap.msg xs := by
    unfold Header
    rw [heap.lenField.after (r 6), heap.dataField.after (r 6)]
    exact ⟨heap.dataField.1, heap.lenField.1, heap.length_eq,
      (fields heap.inputs).after heap.inputs (r 6)⟩
  have caller := (return_slot (r 4)).read_store m (r 6)
  rw [← BitVec.add_zero base]
  align_x86 mapped
  simp only [zeroAdd]
  refine ⟨heap.spillAligned, ?_⟩
  align_x86 hm
  simp only [zeroAdd, addZero]
  rw [heap.wrapper.after (r 6)]
  refine ⟨heap.wrapper.1, heap.lockTime.1, ?_⟩
  rw [← caller]
  split
  · align_x86 hm
    exact sp
  · align_x86 hm
    split
    · exact clock xs _ _ _ _ hm sp header
    · align_x86 hm
      exact cutoff xs _ _ _ _ hm sp header

variable (mapped : Mapped btcdAMD64Entry btcdAMD64 m)
  (apart : Apart (r 4 + 40) btcdAMD64Entry btcdAMD64.size)
  (heap : Heap m (r 4 + 40) (r 0) lock xs)

include mapped apart heap

/-- The existing Go heap and disjoint spill imply alignment at every
instruction before the first RET and at that RET. The saved address
it loads is exactly the caller word from the entry stack. -/
theorem btcd_aligned :
    AlignedUntilRet ⟨btcdAMD64Entry, r, f, m, fs⟩ ∧
    FirstReturn ⟨btcdAMD64Entry, r, f, m, fs⟩ (readLE m (r 4) 8) :=
  (at_entry mapped apart heap).out

/-- The linked btcd helper reaches no direct CALL before its first RET. -/
theorem btcd_noCall : NoCallUntilRet ⟨btcdAMD64Entry, r, f, m, fs⟩ :=
  (at_entry mapped apart heap).noCall

#assert_axioms btcd_aligned
#assert_axioms btcd_noCall

end BtcLean.Impl.ISA.X86.Rattle
