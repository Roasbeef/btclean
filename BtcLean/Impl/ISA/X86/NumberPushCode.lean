import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.Spend.NumberWrite
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.NipBlocks
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The code of btcd's x86-64 PushInt

  PushInt asks the runtime for nine bytes and writes the magnitude of the
  number from the low byte upwards. The last byte takes the sign, or one more
  byte does.

  Checked claims:
  * For zero the routine asks for no buffer. For every other number it asks for
    nine bytes and computes the magnitude.
  * One turn of the loop stores one byte.
  * After the loop the buffer holds the minimal encoding of the number.
  * The end pushes the slice of the buffer.
-/

namespace BtcLean.Impl.ISA.X86.NumberPush

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Script.ScriptNum

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64PushIntBase

/-- The frame of the routine and its two argument slots. -/
abbrev layout : Layout := ⟨112, 16⟩

/-- The words that the routine keeps in its frame. -/
abbrev saved (v stk link : Word) : Segwit.Fields := [(128, 8, v), (120, 8, stk), (112, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g stk main link v buf : Word}
  {depth slots cost x i : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {rs : List (Word × Nat)} {s : State} {n : Int}

/-- For zero the routine goes on with an empty slice. -/
theorem zero
    (h : Kept p H layout sp g depth I start first [(112, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (run : Runs here (sp + word 112) g s) (at_ : s.regs 0 = stk) (none : s.regs 3 = 0) :
    CheckedArrives p s fun u => Runs (here + 97) sp g u ∧
      Kept p H layout sp g depth I start first [(120, 8, stk), (112, 8, link)] cost u.mem ∧
      u.regs 0 = stk ∧ u.regs 1 = 0 ∧ u.regs 2 = 0 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 112 104 [(112, 8, link)]
  rw [at_]
  go_put user code h text 120 8 stk rfl
  go_step text run [none]
  rw [ite_eq_left (by decide)]
  go_step text 97 run [at_]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩, h, at_, rfl,
    rfl, rfl⟩

/-- For another number it asks for a buffer. -/
theorem asks
    (h : Kept p H layout sp g depth I start first [(112, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 112) g s) (at_ : s.regs 0 = stk) (arg : s.regs 3 = v)
    (some' : v ≠ 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved v stk link) cost m ∧
      Enters btcdAMD64MakeSliceBase (here + 55) sp g m u ∧
      u.regs 0 = btcdAMD64ByteTypeBase ∧ u.regs 3 = word 0 ∧ u.regs 1 = word 9 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 112 104 [(112, 8, link)]
  rw [at_]
  go_put user code h text 120 8 stk rfl
  go_step text run [arg]
  rw [ite_eq_right (by simpa using some')]
  go_step text run [arg]
  go_put user code h text 128 8 v rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2281888#64 = btcdAMD64ByteTypeBase by decide, rfl, rfl⟩

/-- The routine computes the magnitude and enters the loop. -/
theorem begins {l : Segwit.Fields} (h : Kept p H layout sp g depth I start first l cost s.mem)
    (mem : (128, 8, v) ∈ l) (code : Linked p I start (here, btcdAMD64PushInt))
    (user : Canonical p) (run : Runs (here + 55) sp g s) :
    CheckedArrives p s fun u => Runs (here + 288) sp g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 0 ∧ u.regs 6 = (if v.toInt < 0 then -v else v) ∧ u.regs 7 = v ∧
      u.regs 1 = word 0 ∧ u.regs 2 = word 9 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have w128 : readLE s.mem (sp + 128#64) 8 = v := h.holds (128, 8, v) mem
  refine from_pc run.pc ?_
  go_step text 288 run [w128]
  refine ⟨h.get user 128 8 (by decide), ?_⟩
  have w128' : readLE s.mem (sp + 128) 8 = v := w128
  rw [w128']
  by_cases neg : v.toInt < 0
  · rw [ite_eq_left (by simpa using neg), ite_eq_left neg]
    exact ⟨rfl, rfl, by dsimp only; decide, _, .refl,
      ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (by simpa using neg), ite_eq_right neg]
  exact ⟨rfl, rfl, by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A store of one byte to the buffer. -/
theorem writes {l : Segwit.Fields} {m : Memory} {a w pc fs : Word} {r : Nat → Word} {f : Flags}
    {post : State → Prop} (h : Kept p H layout sp g depth I start first l cost m)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I buf 9 m)
    (free : ∀ i, i < 9 → ¬H.live first (buf + word i)) (at_ : a = buf + word i) (few : i < 9)
    (run : Kept p H layout sp g depth I start first l cost (storeLE 1 m (buf + word i) w) →
      Mapped here btcdAMD64PushInt (storeLE 1 m (buf + word i) w) →
      CheckedArrives p ⟨pc, r, f, storeLE 1 m (buf + word i) w, fs⟩ post) :
    UserSpan p.writable a 1 ∧ CheckedArrives p ⟨pc, r, f, storeLE 1 m a w, fs⟩ post := by
  subst at_
  have change : Changes [(buf, 9)] m (storeLE 1 m (buf + word i) w) :=
    .store (List.mem_singleton_self _) (by omega) rfl _ _
  have next := h.object own free change
  exact ⟨user.write (own.write.field _ _ (by omega)), run next (code.now next.frame)⟩

/-- Only the low byte of a word counts for a store of one byte. -/
theorem store_low {m : Memory} {a w w' : Word} (same : w.truncate 8 = w'.truncate 8) :
    storeLE 1 m a w = storeLE 1 m a w' := by
  funext x
  rw [store_byte, store_byte, same]

/-- One turn of the loop stores one byte. -/
theorem round {l : Segwit.Fields} {rest : Word}
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I buf 9 s.mem)
    (free : ∀ i, i < 9 → ¬H.live first (buf + word i))
    (run : Runs (here + 288) sp g s) (at_ : s.regs 0 = buf) (left : s.regs 6 = rest)
    (more : 0 < rest.toInt) (idx : s.regs 1 = word i) (size : s.regs 2 = word 9) (few : i < 9) :
    CheckedArrives p s fun u => Runs (here + 288) sp g u ∧
      u.mem = storeLE 1 s.mem (buf + word i) rest ∧
      Kept p H layout sp g depth I start first l cost u.mem ∧
      u.regs 0 = buf ∧ u.regs 6 = rest >>> 8 ∧ u.regs 7 = s.regs 7 ∧
      u.regs 1 = word (i + 1) ∧ u.regs 2 = word 9 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [at_, left, idx, size]
  rw [ite_eq_right (by simpa using more)]
  go_step text run [at_, left, idx, size]
  rw [ite_eq_left (by interval_cases i <;> decide)]
  go_step text run [at_, left, idx, size]
  have next : word i + 1 = word (i + 1) := by rw [word, word, BitVec.ofNat_add]; rfl
  have back : word i + (1 + (buf + -1)) = buf + word i := by
    generalize word i = k
    bv_decide
  refine writes h code user own free back few fun h text => ?_
  go_step text 288 run [at_, left, idx, size, next]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, h,
    at_, by simp [put], rfl, rfl, size⟩

/-- The registers of the slice record. -/
theorem gathers {l : Segwit.Fields} {k : Nat}
    (h : Kept p H layout sp g depth I start first l cost s.mem) (mem : (120, 8, stk) ∈ l)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (run : Runs (here + 456) sp g s) (at_ : s.regs 0 = buf) (idx : s.regs 8 = word k)
    (size : s.regs 2 = word 9) :
    CheckedArrives p s fun u => Runs (here + 97) sp g u ∧ u.mem = s.mem ∧ u.regs 0 = stk ∧
      u.regs 1 = buf ∧ u.regs 2 = word k ∧ u.regs 3 = word 9 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have w120 : readLE s.mem (sp + 120#64) 8 = stk := h.holds (120, 8, stk) mem
  refine from_pc run.pc ?_
  go_step text 97 run [at_, idx, size, w120]
  exact ⟨h.get user 120 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, w120, rfl, rfl, rfl⟩

/-- One more byte takes the sign. -/
theorem widens {l : Segwit.Fields} {w : Word}
    (h : Kept p H layout sp g depth I start first l cost s.mem) (mem : (120, 8, stk) ∈ l)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I buf 9 s.mem)
    (free : ∀ i, i < 9 → ¬H.live first (buf + word i))
    (run : Runs (here + 383) sp g s) (at_ : s.regs 0 = buf) (idx : s.regs 1 = word (i + 1))
    (size : s.regs 2 = word 9) (few : i < 8) (sign : (s.regs 3).truncate 8 = w.truncate 8) :
    CheckedArrives p s fun u => Runs (here + 97) sp g u ∧
      Kept p H layout sp g depth I start first l cost u.mem ∧ u.regs 0 = stk ∧
      u.regs 1 = buf ∧ u.regs 3 = word 9 ∧ u.regs 2 = word (i + 2) ∧
      u.mem = storeLE 1 s.mem (buf + word (i + 1)) w := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have next : word (i + 1) + 1 = word (i + 2) := (BitVec.ofNat_add (i + 1) 1).symm
  have back : word (i + 1) + (1 + (buf + -1)) = buf + word (i + 1) := by
    generalize word (i + 1) = k
    bv_decide
  refine from_pc run.pc ?_
  go_step text run [at_, idx, size]
  rw [ite_eq_left (by interval_cases i <;> decide)]
  go_step text run [at_, idx, size, back]
  rw [store_low (w' := w) sign]
  refine writes h code user own free rfl (by omega) fun h text => ?_
  go_step text run [at_, idx, size, next]
  refine arrives_mono (gathers (s := ⟨_, _, _, _, _⟩) h mem code user
    ⟨?_, run.stack, run.thread, run.low, run.high⟩ at_ rfl size) ?_
  · dsimp only; decide
  intro u ⟨run, same, u0, u1, u2, u3⟩
  exact ⟨run, by rw [same]; exact h, u0, u1, u3, u2, same⟩

/-- After the loop the last byte takes the sign, or one more byte does. -/
theorem signs {l : Segwit.Fields}
    (h : Kept p H layout sp g depth I start first l cost s.mem) (mem : (120, 8, stk) ∈ l)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I buf 9 s.mem)
    (free : ∀ i, i < 9 → ¬H.live first (buf + word i))
    (run : Runs (here + 288) sp g s) (at_ : s.regs 0 = buf) (left : s.regs 6 = 0)
    (idx : s.regs 1 = word (i + 1)) (size : s.regs 2 = word 9) (few : i < 8)
    (arg : s.regs 7 = v) {last : BitVec 8}
    (byte : readLE s.mem (buf + word i) 1 = last.zeroExtend 64) :
    CheckedArrives p s fun u => Runs (here + 97) sp g u ∧
      Kept p H layout sp g depth I start first l cost u.mem ∧ u.regs 0 = stk ∧
      u.regs 1 = buf ∧ u.regs 3 = word 9 ∧
      if (last.zeroExtend 64 : Word) &&& 128 = 0 then u.regs 2 = word (i + 1) ∧
        u.mem = if v.toInt < 0 then storeLE 1 s.mem (buf + word i) (last.zeroExtend 64 ||| -128)
          else s.mem
      else u.regs 2 = word (i + 2) ∧
        u.mem = storeLE 1 s.mem (buf + word (i + 1)) (if v.toInt < 0 then -128 else 0) := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [at_, left, idx, size]
  rw [ite_eq_left (by decide)]
  go_step text run [at_, left, idx, size]
  have less : word (i + 1) + -1 = word i := word_pred (Nat.succ_pos i)
  have next : word (i + 1) + 1 = word (i + 2) := (BitVec.ofNat_add (i + 1) 1).symm
  have back : word (i + 1) + (buf + -1) = buf + word i := by
    rw [BitVec.add_comm buf, ← BitVec.add_assoc, less, BitVec.add_comm]
  have back' : word (i + 2) + (buf + -1) = buf + word (i + 1) := by
    rw [← next]
    generalize word (i + 1) = k
    bv_decide
  rw [less, ite_eq_right (by interval_cases i <;> decide)]
  go_step text run [at_, left, idx, size, back, byte, less]
  refine ⟨user.read (own.read.field _ _ (by omega)), ?_⟩
  by_cases plain : (last.zeroExtend 64 : Word) &&& 128 = 0
  · rw [ite_eq_left (by simp only [beq_iff_eq]; clear byte; bv_decide)]
    simp only [ite_eq_left plain]
    go_step text run [at_, left, idx, size, back, byte, less, arg]
    by_cases neg : v.toInt < 0
    · rw [ite_eq_right (by simpa using neg)]
      simp only [ite_eq_left neg]
      go_step text run [at_, left, idx, size, back, byte, less, arg]
      rw [store_low (w' := last.zeroExtend 64 ||| -128) (by clear byte; bv_decide)]
      refine writes h code user own free rfl (by omega) fun h text => ?_
      go_step text 456 run [at_, idx]
      refine arrives_mono (gathers (s := ⟨_, _, _, _, _⟩) h mem code user
        ⟨?_, run.stack, run.thread, run.low, run.high⟩ at_ rfl size) ?_
      · dsimp only; decide
      intro u ⟨run, same, u0, u1, u2, u3⟩
      exact ⟨run, by rw [same]; exact h, u0, u1, u3, u2, same⟩
    rw [ite_eq_left (by simpa using neg)]
    simp only [ite_eq_right neg]
    go_step text 456 run [at_, idx]
    refine arrives_mono (gathers (s := ⟨_, _, _, _, _⟩) h mem code user
      ⟨?_, run.stack, run.thread, run.low, run.high⟩ at_ rfl size) ?_
    · dsimp only; decide
    intro u ⟨run, same, u0, u1, u2, u3⟩
    exact ⟨run, by rw [same]; exact h, u0, u1, u3, u2, same⟩
  rw [ite_eq_right (by simp only [beq_iff_eq]; clear byte; bv_decide)]
  simp only [ite_eq_right plain]
  go_step text run [at_, left, idx, size, back, byte, less, arg]
  by_cases neg : v.toInt < 0
  · rw [ite_eq_right (by simpa using neg)]
    simp only [ite_eq_left neg]
    go_step text 383 run [at_, left, idx, size, back, byte, less, arg, next]
    refine widens (s := ⟨_, _, _, _, _⟩) (w := -128) h mem code user own free
      ⟨?_, run.stack, run.thread, run.low, run.high⟩ at_ idx size few (by simp [put])
    dsimp only; decide
  rw [ite_eq_left (by simpa using neg)]
  simp only [ite_eq_right neg]
  go_step text 383 run [at_, left, idx, size, back, byte, less, arg, next]
  refine widens (s := ⟨_, _, _, _, _⟩) (w := 0) h mem code user own free
    ⟨?_, run.stack, run.thread, run.low, run.high⟩ at_ idx size few (by simp [put])
  dsimp only; decide

/-- The end pushes the slice that the registers describe, and it returns. -/
theorem finish {x : Item}
    (b : StackStage p H layout rs sp g depth I start first stk main slots
      [(120, 8, stk), (112, 8, link)] cost xs s.mem)
    (code : Linked p I start (here, btcdAMD64PushInt)) (user : Canonical p)
    (quiet : Quiet p I start) (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 97) sp g s)
    (at_ : s.regs 0 = stk) (ptr : s.regs 1 = x.ptr) (size : s.regs 2 = word x.bytes.length)
    (room : s.regs 3 = word x.cap) (free : xs.length < slots) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧
      StackStage p H layout rs sp g depth I start first stk main slots
        [(120, 8, stk), (112, 8, link)] cost (x :: xs) u.mem := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  subst at_
  refine from_pc run.pc ?_
  go_step text run [b.holds.limit, b.holds.count, b.holds.table, next_count]
  have ⟨load16, load8, load0⟩ := b.loads user
  refine ⟨load16, load8, load0, ?_⟩
  go_append user code quiet text run b free here 8627088 x ptr size room
  have k := b.stage.kept
  have ret := known% k 112 8 link
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 104 8 (by decide), k.get user 112 8 (by decide),
    by rwa [show readLE _ (sp + 112#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩, b⟩

end BtcLean.Impl.ISA.X86.NumberPush
