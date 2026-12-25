import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.RV64.ExecutePushStore
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackPush

/-!
  # The code of btcd's PushInt on RV64

  PushInt encodes a number and pushes it on a stack. A number other than zero
  gets a buffer of nine bytes, and a loop writes one byte in each pass. This
  module runs each piece of the linked code. The next module joins them.

  Checked claims:
  * Each piece makes the stated stores and continues at the stated address.
  * The code never calls runtime.growslice, because nine bytes suffice.
-/

namespace BtcLean.Impl.ISA.RV64.PushNumber

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

set_option hygiene false in
/-- Start a block at the given offset of PushInt. The numbers are the start
and the length of the region that the block decodes. -/
macro "push_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64PushInt $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped))

/-- PushInt opens its frame. Zero needs no buffer. -/
theorem openPush (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (stack : r 2 = sp + 120) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 120).toNat)
    (write : Span p.writable sp 144) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64PushIntBase, r, m⟩ (fun t =>
      t.pc = (if r 11 = 0 then btcdRV64PushIntBase + 84 else btcdRV64PushIntBase + 40) ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1), (128, 8, r 10)]) := by
  rw [show btcdRV64PushIntBase = btcdRV64PushIntBase + BitVec.ofNat 64 0 from rfl]
  push_piece 0 40
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex read write align [stack]
  subst eq
  refine ⟨_, .refl, ?_, BitVec.add_zero _, rfl, rfl, rfl, by simp [puts]⟩
  by_cases zero : r 11 = 0
  · rw [ite_eq_left zero, ite_eq_left (by simpa using zero)]
    rfl
  · rw [ite_eq_right zero, ite_eq_right (by simpa using zero)]
    rfl

/-- A number other than zero needs a buffer of nine bytes. -/
theorem askBuffer (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (stack : r 2 = sp) (write : Span p.writable sp 144) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 40, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧ t.regs 1 = btcdRV64PushIntBase + 74 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ByteTypeBase ∧ t.regs 11 = 0 ∧
        t.regs 12 = 9 ∧
        t.mem = puts m sp [(136, 8, r 11),
          (104, 8, if (r 11).toInt < 0 then -r 11 else r 11)]) := by
  push_piece 40 34
  frame_run mapped ex read write align [stack]
  by_cases neg : (r 11).toInt < 0
  · rw [ite_eq_right (by simpa using neg), ite_eq_left neg]
    rv_block mapped
    rv_block mapped
    frame_run mapped ex read write align [stack]
    subst eq
    exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, by simp [puts, word]⟩
  rw [ite_eq_left (by simpa using neg), ite_eq_right neg]
  rv_block mapped
  frame_run mapped ex read write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, by simp [puts, word]⟩

/-- The loop starts with the whole magnitude. -/
theorem startLoop {v buf : Word} (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (stack : r 2 = sp) (read : Span p.readable sp 144) (align : sp.toNat % 8 = 0)
    (at_ : r 10 = buf) (saved : readLE m (sp + 104) 8 = v) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 74, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 252 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf ∧
        t.regs 5 = v ∧ t.regs 6 = 9 ∧ t.regs 7 = 0 ∧ t.mem = m) := by
  push_piece 74 10
  frame_run mapped ex read read align [stack, saved]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, at_, rfl, rfl, rfl, rfl⟩

/-- One pass stores the low byte of the rest. -/
theorem stepLoop {v buf : Word} {i : Nat} (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (at_ : r 10 = buf) (rest : r 5 = v) (size : r 6 = 9) (count : r 7 = word i) (few : i < 9)
    (more : 0 < v.toInt) (allow : p.writable (buf + word i)) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 252, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 252 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf ∧
        t.regs 5 = v >>> 8 ∧ t.regs 6 = 9 ∧ t.regs 7 = word (i + 1) ∧
        t.mem = storeLE 1 m (buf + word i) v) := by
  have next : word i + 1 = word (i + 1) := by simp [word, BitVec.ofNat_add]
  have back : word (i + 1) + (-1 + buf) = buf + word i := by
    rw [← next, BitVec.add_assoc, ← BitVec.add_assoc 1, BitVec.add_comm (word i)]
    simp
  have down : CheckedArrives p ⟨btcdRV64PushIntBase + 252, r, m⟩ (fun t =>
      t = ⟨btcdRV64PushIntBase + 236, put r 11 (word (i + 1)), m⟩) := by
    push_piece 252 12
    rw [rest, ite_eq_right (by simpa using more)]
    rv_block mapped
    rw [size, count, next, ite_eq_left (by interval_cases i <;> decide)]
    subst eq
    exact ⟨_, .refl, rfl⟩
  obtain ⟨_, path, rfl⟩ := down
  suffices h : CheckedArrives p ⟨btcdRV64PushIntBase + 236, put r 11 (word (i + 1)), m⟩ _ by
    obtain ⟨t, more, done⟩ := h
    exact ⟨t, path.trans more, done⟩
  push_piece 236 16
  simp only [at_, rest, back]
  refine putCode mapped ex (byte_access allow) fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped 16
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, at_, by rw [← rest]; rfl, size, rfl, rfl⟩

/-- After the loop the last byte decides where the sign goes. -/
theorem endLoop {last buf : Word} {i : Nat}
    (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (at_ : r 10 = buf) (rest : r 5 = 0) (size : r 6 = 9) (count : r 7 = word (i + 1)) (few : i < 8)
    (allow : p.readable (buf + word i)) (byte : readLE m (buf + word i) 1 = last) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 252, r, m⟩ (fun t =>
      t.pc = (if last &&& 128 = 0 then btcdRV64PushIntBase + 376 else
          btcdRV64PushIntBase + 312) ∧
        t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf ∧ t.regs 5 = buf + word i ∧
        t.regs 6 = 9 ∧ t.regs 7 = word (i + 1) ∧ t.regs 8 = last ∧ t.mem = m) := by
  have back : word (i + 1) + -1 = word i := by
    rw [word, word, BitVec.ofNat_add, BitVec.add_assoc]
    simp
  have down : CheckedArrives p ⟨btcdRV64PushIntBase + 252, r, m⟩ (fun t =>
      t = ⟨btcdRV64PushIntBase + 290, r, m⟩) := by
    push_piece 252 4
    rw [rest, ite_eq_left (by decide)]
    subst eq
    exact ⟨_, .refl, rfl⟩
  obtain ⟨_, path, rfl⟩ := down
  suffices h : CheckedArrives p ⟨btcdRV64PushIntBase + 290, r, m⟩ _ by
    obtain ⟨t, more, done⟩ := h
    exact ⟨t, path.trans more, done⟩
  push_piece 290 22
  rw [count, back, ite_eq_right (by interval_cases i <;> decide)]
  rv_block mapped
  simp only [at_, BitVec.add_comm (word i), byte]
  refine ⟨byte_access allow, ?_⟩
  subst eq
  refine ⟨_, .refl, ?_, rfl, rfl, at_, rfl, size, count, rfl, rfl⟩
  by_cases plain : last &&& 128 = 0
  · exact (ite_eq_left (by simpa using plain)).trans (ite_eq_left plain).symm
  · exact (ite_eq_right (by simpa using plain)).trans (ite_eq_right plain).symm

/-- A low last byte takes the sign. -/
theorem signLast {n last cell buf : Word} (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (stack : r 2 = sp) (read : Span p.readable sp 144) (align : sp.toNat % 8 = 0)
    (at_ : r 10 = buf) (place : r 5 = cell) (size : r 6 = 9) (value : r 8 = last)
    (arg : readLE m (sp + 136) 8 = n) (allow : p.writable cell) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 376, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 392 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf ∧
        t.regs 6 = 9 ∧ t.regs 11 = r 7 ∧
        t.mem = if n.toInt < 0 then storeLE 1 m cell (last ||| -128) else m) := by
  push_piece 376 16
  frame_run mapped ex read read align [stack, arg]
  by_cases neg : n.toInt < 0
  · rw [ite_eq_right (by simpa using neg)]
    rv_block mapped
    simp only [place, value]
    refine putCode mapped ex (byte_access allow) fun next => ?_
    clear mapped
    rename' next => mapped
    rv_block mapped 16
    subst eq
    exact ⟨_, .refl, rfl, stack, rfl, at_, size, rfl, (ite_eq_left neg).symm⟩
  rw [ite_eq_left (by simpa using neg)]
  rv_block mapped 16
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, at_, size, rfl, (ite_eq_right neg).symm⟩

/-- A high last byte needs one more byte for the sign. -/
theorem signMore {n buf : Word} {i : Nat} (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (stack : r 2 = sp) (read : Span p.readable sp 144) (align : sp.toNat % 8 = 0)
    (at_ : r 10 = buf) (size : r 6 = 9) (count : r 7 = word (i + 1)) (few : i < 8)
    (arg : readLE m (sp + 136) 8 = n) (allow : p.writable (buf + word (i + 1))) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 312, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 392 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf ∧
        t.regs 6 = 9 ∧ t.regs 11 = word (i + 2) ∧
        t.mem = storeLE 1 m (buf + word (i + 1)) (if n.toInt < 0 then -128 else 0)) := by
  have next : word (i + 1) + 1 = word (i + 2) := by
    rw [word, word, show i + 2 = i + 1 + 1 from rfl, BitVec.ofNat_add (i + 1)]
    rfl
  have back : word (i + 2) + (-1 + buf) = buf + word (i + 1) := by
    rw [← next, BitVec.add_assoc, ← BitVec.add_assoc 1, BitVec.add_comm (word (i + 1))]
    simp
  have pick : CheckedArrives p ⟨btcdRV64PushIntBase + 312, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 328 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = buf ∧
        t.regs 6 = 9 ∧ t.regs 7 = word (i + 1) ∧ t.regs 5 = (if n.toInt < 0 then -128 else 0) ∧
        t.mem = m) := by
    push_piece 312 16
    frame_run mapped ex read read align [stack, arg]
    by_cases neg : n.toInt < 0
    · rw [ite_eq_right (by simpa using neg)]
      rv_block mapped 16
      subst eq
      exact ⟨_, .refl, rfl, stack, rfl, at_, size, count, (ite_eq_left neg).symm, rfl⟩
    rw [ite_eq_left (by simpa using neg)]
    rv_block mapped 16
    subst eq
    exact ⟨_, .refl, rfl, stack, rfl, at_, size, count, (ite_eq_right neg).symm, rfl⟩
  obtain ⟨⟨_, r1, m1⟩, path, pc, stack1, thread, at1, size1, count1, sign, mem⟩ := pick
  dsimp only at pc stack1 thread at1 size1 count1 sign mem
  subst pc mem
  suffices h : CheckedArrives p ⟨btcdRV64PushIntBase + 328, r1, m1⟩ _ by
    obtain ⟨t, more, done⟩ := h
    exact ⟨t, path.trans more, done⟩
  push_piece 328 48
  rw [count1, size1, next, ite_eq_left (by interval_cases i <;> decide)]
  rv_block mapped
  simp only [at1, sign, back]
  refine putCode mapped ex (byte_access allow) fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, stack1, thread, at1, size1, rfl, rfl⟩

/-- The common end takes the slice. -/
theorem takeSlice {self buf len : Word} (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (stack : r 2 = sp) (read : Span p.readable sp 144) (align : sp.toNat % 8 = 0)
    (at_ : r 10 = buf) (size : r 6 = 9) (count : r 11 = len)
    (home : readLE m (sp + 128) 8 = self) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 392, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 90 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = self ∧
        t.regs 5 = buf ∧ t.regs 6 = len ∧ t.regs 7 = 9 ∧ t.mem = m) := by
  push_piece 392 12
  frame_run mapped ex read read align [stack, home]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, at_, count, size, rfl⟩

/-- Zero is the empty slice. -/
theorem emptySlice (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 84, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 90 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.regs 5 = 0 ∧ t.regs 6 = 0 ∧ t.regs 7 = 0 ∧ t.mem = m) := by
  refine region_enter (isa_region btcdRV64PushInt 84 6).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped 6
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
-- One block holds the test of the slice and the four stores.
/-- PushInt appends the slice to the stack. -/
theorem appendSlice {vm main : Word} {d slots : Nat}
    (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (stack : r 2 = sp) (self : r 10 = vm + 288)
    (engine : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (header : NewEngine.SliceAt m (vm + 288) main (word d) (word slots))
    (space : d + 1 ≤ slots) (small : slots < 2 ^ 32)
    (update : DataAccess p.writable (vm + 296) 8)
    (write : Span p.writable (StackPush.slot main d) 24)
    (align : (StackPush.slot main d).toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (engineFlag : DisjointRead (vm + 296) 8 btcdRV64Barrier 4)
    (slotFlag : DisjointRead (StackPush.slot main d) 24 btcdRV64Barrier 4) :
    CheckedArrives p ⟨btcdRV64PushIntBase + 90, r, m⟩ (fun t =>
      t.pc = btcdRV64PushIntBase + 226 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.mem = StackPush.write m vm main d (r 5) (r 6) (r 7)) := by
  have a296 : DataAccess p.readable (vm + 296) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have a288 : DataAccess p.readable (vm + 288) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have a304 : DataAccess p.readable (vm + 304) 8 :=
    Spend.rvSlot engine lined (by decide) (by decide) (by decide)
  have first : readLE m (vm + 288) 8 = main := by
    simpa using header.1
  have long : readLE m (vm + 296#64) 8 = word d := by
    rw [show vm + 296#64 = vm + 288 + 8 by rw [BitVec.add_assoc]; rfl]; exact header.2.1
  have room : readLE m (vm + 304#64) 8 = word slots := by
    rw [show vm + 304#64 = vm + 288 + 16 by rw [BitVec.add_assoc]; rfl]; exact header.2.2
  have succ : word d + 1 = word (d + 1) := by simp [word, BitVec.ofNat_add]
  have place : 24 * word (d + 1) + (-24 + main) = StackPush.slot main d := by
    rw [← Execute.slotAddress main d, BitVec.add_assoc]
    rfl
  have shift (c : Word) : 24 * word (d + 1) + (-24 + (main + c)) = StackPush.slot main d + c := by
    rw [← place]
    simp only [BitVec.add_assoc]
  push_piece 90 136
  frame_run mapped ex engine engine lined [self, a296, a288, a304, first, long, room, succ]
  have count (n : Nat) (h : n ≤ slots) : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_left (by rw [count _ space, count _ le_rfl]; simpa using space)]
  rv_block mapped
  simp only [self, BitVec.add_assoc, BitVec.reduceAdd]
  refine putCode mapped ex update fun next => ?_
  clear mapped
  rename' next => mapped
  rv_block mapped
  simp only [place, shift, store64]
  row_store write align
  row_store write align
  have addr : site + (104#64 + (8151040 + 1638)) = btcdRV64Barrier := by subst eq; rfl
  have zero : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 296#64) (word (d + 1)))
      (StackPush.slot main d + 8) (r 6)) (StackPush.slot main d + 16) (r 7))
      btcdRV64Barrier 4 = 0 :=
    ((slotFlag.storeField 16 8 (by decide)).read_store _ _).trans
      (((slotFlag.storeField 8 8 (by decide)).read_store _ _).trans
        ((engineFlag.read_store _ _).trans off))
  rw [addr, zero]
  refine ⟨flag, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped 136
  subst eq
  exact ⟨slot_first 8 write align (by decide) (by decide), _, .refl, rfl, stack, rfl,
    by simp [StackPush.write, store64]⟩

/-- PushInt returns to its caller. -/
theorem leavePush {ra : Word} (image : Mapped btcdRV64PushIntBase btcdRV64PushInt m)
    (run : TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64PushIntBase + 226, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 120 ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64PushIntBase
      btcdRV64PushInt.size) := Need.some.mpr run
  rv_block image
  rw [stack, link]
  exact ⟨read, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.PushNumber
