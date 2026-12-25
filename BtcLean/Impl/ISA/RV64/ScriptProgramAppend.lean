import BtcLean.Impl.ISA.RV64.ScriptHashReplace
import BtcLean.Impl.ISA.RV64.ScriptProgramVerify

/-!
  # verifyWitnessProgram appends the witness script on RV64

  After growslice returns, the function stores the longer list in the engine
  and the header of the script as its third entry. It then passes the other
  items of the witness to setStack.

  Checked claims:
  * The memory at the call to setStack is the one of the same append in
    Execute.
  * The count of the items is one less than the count of the witness.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.ScriptHash (appended)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp vm arr q data len cap room more count : Word}

/-- After the reply of growslice the function stores the new list and passes the
witness to setStack. The write barrier is off. -/
theorem appendScript (mapped : Mapped verify btcdRV64VerifyWitnessProgram m)
    (ex : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (safe : DisjointRead vm 440 verify btcdRV64VerifyWitnessProgram.size)
    (safeList : DisjointRead arr 72 verify btcdRV64VerifyWitnessProgram.size)
    (frame : Span p.readable sp 424) (aligned : sp.toNat % 8 = 0)
    (write : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (list : Span p.writable arr 72) (listAligned : arr.toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (away : DisjointRead vm 440 btcdRV64Barrier 4 ∧ DisjointRead arr 72 btcdRV64Barrier 4)
    (apart : DisjointRead vm 440 sp 424 ∧ DisjointRead arr 72 sp 424 ∧
      DisjointRead arr 72 vm 440)
    (top : r 2 = sp) (reply : r 10 = arr ∧ r 11 = 3 ∧ r 12 = more)
    (saved : readLE m (sp + 392) 8 = vm)
    (script : readLE m (sp + 232) 8 = data ∧ readLE m (sp + 160) 8 = len ∧
      readLE m (sp + 176) 8 = cap)
    (witness : readLE m (sp + 400) 8 = q ∧ readLE m (sp + 408) 8 = count ∧
      readLE m (sp + 416) 8 = room) :
    CheckedArrives p ⟨verify + 728, r, m⟩ fun t =>
      t.pc = btcdRV64SetStackBase ∧ t.regs 1 = verify + 850 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = q ∧
      t.regs 12 = count + -1 ∧ t.regs 13 = room ∧ t.mem = appended m vm arr more data len cap := by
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
  have quiet1 := kept1 144 (by decide) m more away1 off
  have spill (o : Word) (x : Word) (fits : o.toNat + 8 ≤ 424) (old : readLE m (sp + o) 8 = x) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 144#64) more) (vm + 128#64) arr)
        (vm + 136#64) 3) (sp + o) 8 = x := by
    have gap : DisjointRead vm 440 (sp + o) 8 := by simpa using frameEngine.field o.toNat 8 fits
    exact kept1 136 (by decide) _ _ gap (kept1 128 (by decide) _ _ gap
      (kept1 144 (by decide) _ _ gap old))
  have spill2 (o : Word) (x : Word) (fits : o.toNat + 8 ≤ 424) (old : readLE m (sp + o) 8 = x) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 144#64) more) (vm + 128#64) arr)
        (vm + 136#64) 3) (arr + 56#64) len) (sp + o) 8 = x :=
    kept2 56 (by decide) _ _ (by simpa using frameList.field o.toNat 8 fits) (spill o x fits old)
  have quiet : readLE (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 144#64) more)
      (vm + 128#64) arr) (vm + 136#64) 3) (arr + 56#64) len) (arr + 64#64) cap) btcdRV64Barrier 4 =
      0 := kept2 64 (by decide) _ _ away2 (kept2 56 (by decide) _ _ away2
        (kept1 136 (by decide) _ _ away1 (kept1 128 (by decide) _ _ away1 quiet1)))
  simp only [BitVec.ofNat_eq_ofNat] at saved script quiet1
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
  have third (x : Word) : 24#64 * 3#64 + (-24 + (arr + x)) = arr + (48#64 + x) := by
    rw [← BitVec.add_assoc, show 24#64 * 3#64 + -24 = 48#64 by decide, ← BitVec.add_assoc,
      ← BitVec.add_assoc, BitVec.add_comm 48#64]
  have third0 : 24#64 * 3#64 + (-24 + arr) = arr + 48#64 := by
    rw [← BitVec.add_assoc, show 24#64 * 3#64 + -24 = 48#64 by decide, BitVec.add_comm]
  have s1 := spill 160 len (by decide) script.2.1
  simp only [BitVec.ofNat_eq_ofNat] at s1 a11 third third0
  simp only [top, a10, a11, BitVec.ofNat_eq_ofNat, third, BitVec.reduceAdd, s1, store64]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot list listAligned (by decide) (by decide) (by decide), ?_⟩
  rv_window i4 ex
  have s2 := spill2 176 cap (by decide) script.2.2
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
      (vm + 128#64) arr) (vm + 136#64) 3) (arr + 56#64) len) (arr + 64#64) cap) (sp + 232#64) 8 =
      data := kept2 64 (by decide) _ _ (frameList.field 232 8 (by decide))
        (spill2 232 data (by decide) script.1)
  rv_window i5 ex
  simp only [BitVec.ofNat_eq_ofNat] at s3 third0
  simp only [top, BitVec.ofNat_eq_ofNat, s3]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  simp only [BitVec.ofNat_eq_ofNat] at i5
  rv_window i5 ex
  simp only [third0, store64]
  refine ⟨Spend.rvSlot list listAligned (by decide) (by decide) (by decide), ?_⟩
  have last (o : Word) (x : Word) (fits : o.toNat + 8 ≤ 424) (old : readLE m (sp + o) 8 = x) :
      readLE (appended m vm arr more data len cap) (sp + o) 8 = x := by
    have gap : DisjointRead arr 72 (sp + o) 8 := by simpa using frameList.field o.toNat 8 fits
    exact kept2 48 (by decide) _ _ gap (kept2 64 (by decide) _ _ gap (spill2 o x fits old))
  have w1 := last 400 q (by decide) witness.1
  have w2 := last 408 count (by decide) witness.2.1
  have w3 := last 416 room (by decide) witness.2.2
  simp only [appended, BitVec.ofNat_eq_ofNat] at i6 w1 w2 w3
  rv_window i6 ex
  simp only [top, BitVec.ofNat_eq_ofNat, w1, w2, w3]
  exact ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    Spend.rvSlot frame aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
