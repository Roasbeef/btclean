import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.RV64.PushNumberCode
import BtcLean.Impl.ISA.Spend.NumberWrite

/-!
  # How btcd's PushInt writes a number on RV64

  This module joins the pieces of PushInt between the return of the allocator
  and the append to the stack.

  Checked claims:
  * The loop writes the magnitude, and the last step adds the sign.
  * Only the new buffer changes.
-/

namespace BtcLean.Impl.ISA.RV64.PushNumber

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp buf : Word} {x i : Nat} {n : Int}

/-- One run after another. -/
theorem after {s t : State} {post : State → Prop} (path : CheckedTrace p s t)
    (h : CheckedArrives p t post) : CheckedArrives p s post := by
  obtain ⟨u, more, done⟩ := h
  exact ⟨u, path.trans more, done⟩

/-- A store to the buffer. -/
theorem buffer_store {v : Word} (lt : i < 9) :
    Changes [(buf, 9)] m (storeLE 1 m (buf + word i) v) :=
  .store (off := i) (width := 1) (.head _) (by omega)
    rfl _ _

/-- The loop writes the first bytes of the magnitude. -/
theorem runLoop (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (at_ : r 10 = buf) (rest : r 5 = BitVec.ofNat 64 x) (size : r 6 = 9) (count : r 7 = 0)
    (small : x < 2 ^ 63) (few : i ≤ (magnitudeBytes x).length) (allow : Span p.writable buf 9) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 252, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 252 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf ∧
        t.regs 5 = BitVec.ofNat 64 (x / 256 ^ i) ∧ t.regs 6 = 9 ∧ t.regs 7 = word i ∧
        Digits buf x i t.mem ∧ Changes [(buf, 9)] m t.mem) := by
  induction i with
  | zero =>
    exact ⟨_, .refl, rfl, rfl, rfl, at_, by simpa using rest, size, count,
      fun j lt => absurd lt (Nat.not_lt_zero j), .refl⟩
  | succ i ih =>
    obtain ⟨⟨_, r1, m1⟩, path, pc, stack1, thread1, at1, rest1, size1, count1, digits, writes⟩ :=
      ih (by omega)
    dsimp only at pc stack1 thread1 at1 rest1 size1 count1 digits writes
    subst pc
    have eight := magnitude_few small
    have code := Deletion.codeApart allow run.2
    refine after path ?_
    obtain ⟨t, more, pc, stack2, thread2, at2, rest2, size2, count2, mem⟩ :=
      stepLoop (r := r1) (writes.mapped (.single code) image) run at1 rest1 size1 count1 (by omega)
        ((rest_more small).mpr few) (allow.2 i (by omega))
    refine ⟨t, more, pc, stack2.trans stack1, thread2.trans thread1, at2,
      rest2.trans (rest_step small), size2, count2, ?_, writes.trans ?_⟩
    · rw [mem]
      exact digits.step rfl (by omega)
    rw [mem]
    exact buffer_store (by omega)

/-- The magnitude of a number in a register. -/
theorem magnitude_word (small : n.natAbs < 2 ^ 63) :
    (if (BitVec.ofInt 64 n).toInt < 0 then -BitVec.ofInt 64 n else BitVec.ofInt 64 n) =
      BitVec.ofNat 64 n.natAbs := by
  have eq : (BitVec.ofInt 64 n).toInt = n := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  rw [eq]
  split
  · rw [← BitVec.ofInt_neg, ← BitVec.ofInt_natCast]
    congr 1
    omega
  rw [← BitVec.ofInt_natCast]
  congr 1
  omega

/-- PushInt fills the new buffer with the encoding of the number. -/
theorem fill (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (stack : r 2 = sp) (read : Span p.readable sp 144) (align : sp.toNat % 8 = 0)
    (at_ : r 10 = buf) (saved : readLE m (sp + 104) 8 = BitVec.ofNat 64 n.natAbs)
    (arg : readLE m (sp + 136) 8 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 63) (some : n ≠ 0)
    (allow : Span p.writable buf 9) (look : Span p.readable buf 9)
    (apart : DisjointRead buf 9 sp 144) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 74, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 392 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf ∧
        t.regs 6 = 9 ∧ t.regs 11 = word (encode n).length ∧ Stored buf (encode n) t.mem ∧
        Changes [(buf, 9)] m t.mem) := by
  obtain ⟨i, len⟩ : ∃ i, (magnitudeBytes n.natAbs).length = i + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun none => by
      have := (magnitude_more n.natAbs 0).mpr (by simpa using some)
      omega
  have eight := magnitude_few small
  have code := Deletion.codeApart allow run.2
  have sign : (BitVec.ofInt 64 n).toInt < 0 ↔ n < 0 := by
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le] <;> omega
  obtain ⟨⟨_, r1, m1⟩, path1, pc1, stack1, thread1, at1, rest1, size1, count1, mem1⟩ :=
    startLoop image run stack read align at_ saved
  dsimp only at pc1 stack1 thread1 at1 rest1 size1 count1 mem1
  subst pc1 mem1
  refine after path1 ?_
  obtain ⟨⟨_, r2, m2⟩, path2, pc2, stack2, thread2, at2, rest2, size2, count2, digits, writes2⟩ :=
    runLoop image run at1 rest1 size1 count1 small len.ge allow
  dsimp only at pc2 stack2 thread2 at2 rest2 size2 count2 digits writes2
  subst pc2
  refine after path2 ?_
  obtain ⟨⟨_, r3, m3⟩, path3, pc3, stack3, thread3, at3, place3, size3, count3, last3, mem3⟩ :=
    endLoop (writes2.mapped (.single code) image) run at2 (rest2.trans (rest_done len.le)) size2
      count2 (by omega) (look.2 i (by omega)) digits.final
  dsimp only at pc3 stack3 thread3 at3 place3 size3 count3 last3 mem3
  subst mem3
  refine after path3 ?_
  have image3 := writes2.mapped (.single code) image
  have arg3 := (writes2.read (.single (apart.field 136 8 (by decide)))).trans arg
  have stack3' := stack3.trans (stack2.trans stack1)
  have thread3' := thread3.trans (thread2.trans thread1)
  by_cases free : BitVec.ofNat 64 (n.natAbs / 256 ^ i % 256) &&& 128 = 0
  · rw [ite_eq_left free] at pc3
    subst pc3
    obtain ⟨⟨_, r4, m4⟩, path4, pc4, stack4, thread4, at4, size4, count4, mem4⟩ :=
      signLast image3 run stack3' read align at3 place3 size3 last3 arg3 (allow.2 i (by omega))
    dsimp only at pc4 stack4 thread4 at4 size4 count4 mem4
    obtain ⟨stored, length⟩ := digits.signed len (by omega) rfl free
    simp only [sign] at mem4
    subst mem4
    refine ⟨_, path4, pc4, stack4, thread4.trans thread3', at4, size4,
      (count4.trans count3).trans (by rw [length]), stored, ?_⟩
    dsimp only
    split
    · exact writes2.trans (buffer_store (by omega))
    exact writes2
  rw [ite_eq_right free] at pc3
  subst pc3
  have seven : i ≤ 7 := by omega
  obtain ⟨⟨_, r4, m4⟩, path4, pc4, stack4, thread4, at4, size4, count4, mem4⟩ :=
    signMore image3 run stack3' read align at3 size3 count3 (by omega) arg3
      (allow.2 (i + 1) (by omega))
  dsimp only at pc4 stack4 thread4 at4 size4 count4 mem4
  obtain ⟨stored, length⟩ := digits.extended len (by omega) rfl free
  simp only [sign] at mem4
  subst mem4
  exact ⟨_, path4, pc4, stack4, thread4.trans thread3', at4, size4,
    count4.trans (by rw [length]), stored, writes2.trans (buffer_store (by omega))⟩

end BtcLean.Impl.ISA.RV64.PushNumber
