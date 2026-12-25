import BtcLean.Impl.ISA.RV64.ExecuteFinish
import BtcLean.Impl.ISA.RV64.SavedStackCopy

/-!
  # Step appends the redeem script to the script list on RV64

  The script list of the engine has two entries and no room, so Step asks
  growslice for a new array. It writes the redeem script behind the two old
  entries. Then it calls setStack with all saved items except the last one.

  Checked claims:
  * Step asks growslice to extend the list by one header.
  * After the reply the engine holds the new list with the redeem script at
    index two, and Step calls setStack with the remaining items.
  * After setStack, Step goes on to select the next script.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp vm pair arr q data len cap room more : Word} {n : Nat}

/-- The script list is full, so Step calls growslice. -/
theorem growCall (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (jump : Mapped btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceTrampoline m)
    (jumpEx : TextAccess p btcdRV64GrowSliceTrampolineBase btcdRV64GrowSliceTrampoline.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (top : r 2 = sp) (nil : r 10 = 0) (saved : readLE m (sp + 264) 8 = vm)
    (list : readLE m (vm + 128) 8 = pair ∧ readLE m (vm + 136) 8 = 2 ∧
      readLE m (vm + 144) 8 = 2) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 480, r, m⟩ fun t =>
      t.pc = btcdRV64GrowSliceBase ∧ t.regs 1 = btcdRV64EngineStepBase + 520 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = pair ∧ t.regs 11 = 3 ∧ t.regs 12 = 2 ∧
      t.regs 13 = 1 ∧ t.regs 14 = btcdRV64ByteSliceTypeBase ∧ t.mem = m := by
  simp only [BitVec.ofNat_eq_ofNat] at saved list
  rv_window mapped ex
  rw [nil, ite_eq_right (by decide)]
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, saved, list]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  change CheckedArrives p ⟨btcdRV64GrowSliceTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The new script list in the engine and the redeem script behind the two old
entries. -/
def appended (m : Memory) (vm arr more data len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 144) more)
    (vm + 128) arr) (vm + 136) 3) (arr + 56) len) (arr + 64) cap) (arr + 48) data

/-- After the reply Step stores the new list and calls setStack. The write
barrier is off. -/
theorem restoreCall (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safeList : DisjointRead arr 72 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (list : Span p.writable arr 72) (listAligned : arr.toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (away : DisjointRead (vm + 128) 24 btcdRV64Barrier 4 ∧
      DisjointRead arr 72 btcdRV64Barrier 4)
    (apart : DisjointRead vm 440 sp 296 ∧ DisjointRead arr 72 sp 296 ∧
      DisjointRead arr 72 vm 440)
    (top : r 2 = sp) (reply : r 10 = arr ∧ r 11 = 3 ∧ r 12 = more)
    (saved : readLE m (sp + 264) 8 = vm)
    (redeem : readLE m (sp + 216) 8 = data ∧ readLE m (sp + 96) 8 = len ∧
      readLE m (sp + 112) 8 = cap)
    (slice : readLE m (vm + 264) 8 = q ∧ readLE m (vm + 272) 8 = word (n + 1) ∧
      readLE m (vm + 280) 8 = room) (fits : n ≤ room.toNat) (few : n + 1 < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 520, r, m⟩ fun t =>
      t.pc = btcdRV64SetStackBase ∧ t.regs 1 = btcdRV64EngineStepBase + 652 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = q ∧
      t.regs 12 = word n ∧ t.mem = appended m vm arr more data len cap := by
  obtain ⟨a10, a11, a12⟩ := reply
  obtain ⟨away1, away2⟩ := away
  obtain ⟨frameEngine, frameList, engineList⟩ := apart
  have kept1 {a x : Word} {n : Nat} (off : Nat) (fits : off + 8 ≤ 440) (m' : Memory) (v : Word)
      (gap : DisjointRead vm 440 a n) (old : readLE m' a n = x) :
      readLE (storeLE 8 m' (vm + BitVec.ofNat 64 off) v) a n = x :=
    ((gap.storeField off 8 fits).read_store _ _).trans old
  have kept2 {a x : Word} {n : Nat} (off : Nat) (fits : off + 8 ≤ 72) (m' : Memory) (v : Word)
      (gap : DisjointRead arr 72 a n) (old : readLE m' a n = x) :
      readLE (storeLE 8 m' (arr + BitVec.ofNat 64 off) v) a n = x :=
    ((gap.storeField off 8 fits).read_store _ _).trans old
  have i1 := mapped.afterStore 8 more (safe.storeField 144 8 (by decide))
  have i2 := i1.afterStore 8 arr (safe.storeField 128 8 (by decide))
  have i3 := i2.afterStore 8 3 (safe.storeField 136 8 (by decide))
  have i4 := i3.afterStore 8 len (safeList.storeField 56 8 (by decide))
  have i5 := i4.afterStore 8 cap (safeList.storeField 64 8 (by decide))
  have i6 := i5.afterStore 8 data (safeList.storeField 48 8 (by decide))
  have list1 {x : Word} (off : Nat) (low : 128 ≤ off) (high : off + 8 ≤ 152) (m' : Memory)
      (v : Word) (old : readLE m' btcdRV64Barrier 4 = x) :
      readLE (storeLE 8 m' (vm + BitVec.ofNat 64 off) v) btcdRV64Barrier 4 = x := by
    have gap := away1.storeField (off - 128) 8 (by omega)
    rw [BitVec.add_assoc, show (128 : Word) = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add,
      Nat.add_sub_cancel' low] at gap
    exact (gap.read_store _ _).trans old
  have quiet1 := list1 144 (by decide) (by decide) m more off
  have spill (o : Word) (x : Word) (fits : o.toNat + 8 ≤ 296) (old : readLE m (sp + o) 8 = x) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 144#64) more) (vm + 128#64) arr)
        (vm + 136#64) 3) (sp + o) 8 = x := by
    have gap : DisjointRead vm 440 (sp + o) 8 := by simpa using frameEngine.field o.toNat 8 fits
    exact kept1 136 (by decide) _ _ gap (kept1 128 (by decide) _ _ gap
      (kept1 144 (by decide) _ _ gap old))
  have spill2 (o : Word) (x : Word) (fits : o.toNat + 8 ≤ 296) (old : readLE m (sp + o) 8 = x) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 144#64) more) (vm + 128#64) arr)
        (vm + 136#64) 3) (arr + 56#64) len) (sp + o) 8 = x :=
    kept2 56 (by decide) _ _ (by simpa using frameList.field o.toNat 8 fits) (spill o x fits old)
  have quiet : readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 144#64) more)
      (vm + 128#64) arr) (vm + 136#64) 3) (arr + 56#64) len) (arr + 64#64) cap) btcdRV64Barrier 4 =
      0 := kept2 64 (by decide) _ _ away2 (kept2 56 (by decide) _ _ away2
        (list1 136 (by decide) (by decide) _ _ (list1 128 (by decide) (by decide) _ _ quiet1)))
  simp only [BitVec.ofNat_eq_ofNat] at saved redeem quiet1
  rv_window mapped ex
  simp only [top, BitVec.ofNat_eq_ofNat, saved, a12, store64]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rv_window i1 ex
  refine ⟨flag, ?_⟩
  change CheckedArrives p ⟨if decide (BitVec.zeroExtend 64
    (readLE _ btcdRV64Barrier 4) = 0) = true then _ else _, _, _⟩ _
  rw [quiet1, ite_eq_left (by decide)]
  rv_window i1 ex
  simp only [a10, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rv_window i2 ex
  simp only [a11, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rv_window i3 ex
  have third (x : Word) : 3#64 * 24 + (-24 + (arr + x)) = arr + (48#64 + x) := by
    rw [← BitVec.add_assoc, show 3#64 * 24 + -24 = 48#64 by decide, ← BitVec.add_assoc,
      ← BitVec.add_assoc, BitVec.add_comm 48#64]
  have third0 : 3#64 * 24 + (-24 + arr) = arr + 48#64 := by
    rw [← BitVec.add_assoc, show 3#64 * 24 + -24 = 48#64 by decide, BitVec.add_comm]
  have s1 := spill 96 len (by decide) redeem.2.1
  simp only [BitVec.ofNat_eq_ofNat] at s1 a11 third third0
  simp only [top, a10, a11, BitVec.ofNat_eq_ofNat, third, BitVec.reduceAdd, s1, store64]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot list listAligned (by decide) (by decide) (by decide), ?_⟩
  rv_window i4 ex
  have s2 := spill2 112 cap (by decide) redeem.2.2
  simp only [BitVec.ofNat_eq_ofNat] at s2
  simp only [top, BitVec.ofNat_eq_ofNat, third, BitVec.reduceAdd, s2, store64]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot list listAligned (by decide) (by decide) (by decide), ?_⟩
  rv_window i5 ex
  refine ⟨flag, ?_⟩
  change CheckedArrives p ⟨if (BitVec.zeroExtend 64
    (readLE _ btcdRV64Barrier 4) != 0) = true then _ else _, _, _⟩ _
  rw [quiet, ite_eq_right (by decide)]
  have s3 : readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 144#64) more)
      (vm + 128#64) arr) (vm + 136#64) 3) (arr + 56#64) len) (arr + 64#64) cap) (sp + 216#64) 8 =
      data := kept2 64 (by decide) _ _ (frameList.field 216 8 (by decide))
        (spill2 216 data (by decide) redeem.1)
  rv_window i5 ex
  simp only [BitVec.ofNat_eq_ofNat] at s3 third0
  simp only [top, BitVec.ofNat_eq_ofNat, s3]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  simp only [BitVec.ofNat_eq_ofNat] at i5
  rv_window i5 ex
  simp only [third0, store64]
  refine ⟨Spend.rvSlot list listAligned (by decide) (by decide) (by decide), ?_⟩
  have field (o : Word) (x : Word) (fits : o.toNat + 8 ≤ 440)
      (g1 : ∀ i : Fin 8, 8 ≤ (o + BitVec.ofNat 64 i - 144).toNat)
      (g2 : ∀ i : Fin 8, 8 ≤ (o + BitVec.ofNat 64 i - 128).toNat)
      (g3 : ∀ i : Fin 8, 8 ≤ (o + BitVec.ofNat 64 i - 136).toNat)
      (old : readLE m (vm + o) 8 = x) :
      readLE (appended m vm arr more data len cap) (vm + o) 8 = x := by
    have gap : DisjointRead arr 72 (vm + o) 8 := by simpa using engineList.field o.toNat 8 fits
    refine kept2 48 (by decide) _ _ gap (kept2 64 (by decide) _ _ gap
      (kept2 56 (by decide) _ _ gap ?_))
    exact ((DisjointRead.atOffsets vm g3).read_store _ _).trans
      (((DisjointRead.atOffsets vm g2).read_store _ _).trans
        (((DisjointRead.atOffsets vm g1).read_store _ _).trans old))
  have f1 := field 264 q (by decide) (by decide) (by decide) (by decide) slice.1
  have f2 := field 272 _ (by decide) (by decide) (by decide) (by decide) slice.2.1
  have f3 := field 280 room (by decide) (by decide) (by decide) (by decide) slice.2.2
  have less : word (n + 1) + -1#64 = word n := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  simp only [appended, BitVec.ofNat_eq_ofNat] at i6 f1 f2 f3
  rv_window i6 ex
  simp only [BitVec.ofNat_eq_ofNat, f2, f3, less]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  have small : (word n).toNat = n := by rw [word, BitVec.toNat_ofNat]; omega
  rw [ite_eq_right (by rw [decide_eq_true_iff, small]; omega)]
  rv_window i6 ex
  simp only [BitVec.ofNat_eq_ofNat, f1]
  exact ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), _, .refl, rfl, rfl, top, rfl,
    rfl, rfl, rfl, rfl⟩

/-- After setStack, Step selects the next script. -/
theorem restored (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (saved : readLE m (sp + 264) 8 = vm) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 652, r, m⟩ fun t =>
      t.pc = btcdRV64EngineStepBase + 814 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
      t.mem = m := by
  rv_window mapped ex
  rw [top, saved]
  exact ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), _, .refl, rfl, top, rfl,
    rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
