import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.X86.GrowRun

/-!
  # The code of the method Write of bytes.Buffer on x86-64

  The method extends the slice of the buffer, or it calls grow first. Then it
  copies the input behind the old bytes.

  Checked claims:
  * Each block ends at the next call with the registers of that call, or at the
    return.
-/

namespace BtcLean.Impl.ISA.X86.BufferWrite

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed word_sub)
open BtcLean.Impl.ISA.X86.BufferGrow (header)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64BufferWriteBase

/-- The frame of the method and its four argument slots. -/
abbrev layout : Layout := ⟨40, 32⟩

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g link o ptr src : Word}
  {depth cost len room n : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The arguments in the frame, for the time after a call of grow. -/
abbrev saved (link o src : Word) (n : Nat) : Fields :=
  [(64, 8, word n), (56, 8, src), (48, 8, o), (40, 8, link)]

/-- A word is not above a larger one. -/
theorem under_words {a b : Nat} (le : a ≤ b) (small : b < 2 ^ 63) :
    ¬(!(decide ((word a).toNat < (word b).toNat) || word a == word b)) = true := by
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · have left : (word a).toNat = a := Nat.mod_eq_of_lt (by omega)
    have right : (word b).toNat = b := Nat.mod_eq_of_lt (by omega)
    simp [left, right, lt]
  simp

/-- The method extends the slice, or it calls grow. -/
theorem opens (b : Handles p H layout rs sp g depth I start first [(40, 8, link)] cost o 40
      (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferWrite)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 40) g s) (r0 : s.regs 0 = o) (r3 : s.regs 3 = src)
    (r1 : s.regs 1 = word n) (fits : len ≤ room) (small : room < 2 ^ 62) (few : n < 2 ^ 62) :
    CheckedArrives p s fun u => ∃ m,
      (len + n ≤ room ∧ Runs (here + 107) sp g u ∧ u.mem = m ∧
          Handles p H layout rs sp g depth I start first [(40, 8, link)] cost o 40
            (header ptr (len + n) room) m ∧
          u.regs 0 = o ∧ u.regs 3 = src ∧ u.regs 1 = word n ∧ u.regs 2 = word len) ∨
        room < len + n ∧ Handles p H layout rs sp g depth I start first (saved link o src n) cost o
          40 (header ptr len room) m ∧ Enters btcdAMD64BufferGrowBase (here + 89) sp g m u ∧
        u.regs 0 = o ∧ u.regs 3 = word n := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 40 32 [(40, 8, link)]
  have b := b.turn h
  simp only [r3]
  refine b.save user code 56 8 (x := src) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  go_step text run [r0]
  refine b.fill user code 32 1 (x := 0) (of_decide_eq_true rfl) (by decide)
    (fun q => read_mark false _ q) fun _ b text => ?_
  go_step text run [r0, r1, part% b 8 8 (word len), part% b 16 8 (word room)]
  refine ⟨b.get user 8 8 (by decide), b.get user 16 8 (by decide), ?_⟩
  rw [word_sub fits]
  have order : (decide (BitVec.toInt (word (room - len)) < BitVec.toInt (word n)) = true) ↔
      room < len + n := by
    rw [decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega
  by_cases more : room < len + n
  · rw [ite_eq_left (order.mpr more)]
    refine from_pc (a := here + 66#64) (by dsimp only; decide) ?_
    go_step text run [r0]
    refine b.save user code 48 8 (x := o) (of_decide_eq_true rfl) (by decide)
      (fun q => read_word _ _ q) fun _ b text => ?_
    go_step text run [r3]
    have b := b.forget (l' := [(48, 8, o), (40, 8, link)]) (F := header ptr len room) (by simp)
      fun _ mem => .tail _ mem
    refine b.save user code 56 8 (x := src) (of_decide_eq_true rfl) (by decide)
      (fun q => read_word _ _ q) fun _ b text => ?_
    go_step text run [r1]
    refine b.save user code 64 8 (x := word n) (of_decide_eq_true rfl) (by decide)
      (fun q => read_word _ _ q) fun _ b text => ?_
    go_step text run [r1]
    exact ⟨b.stage.kept.below user deep, by dsimp only; decide, _, .refl, _, .inr ⟨more, b,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, r0, rfl⟩⟩
  rw [ite_eq_right (mt order.mp more)]
  go_step text run [r1]
  have total : word len + word n = word (len + n) := (BitVec.ofNat_add ..).symm
  rw [total, ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  go_step text run [r0]
  have b := b.forget (l' := [(40, 8, link)]) (F := [(0, 8, ptr), (16, 8, word room), (24, 8, 0)])
    (by simp) (by simp [header])
  refine b.fill user code 8 8 (x := word (len + n)) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  go_step text run []
  exact ⟨by dsimp only; decide, _, .refl, _, .inl ⟨by omega, ⟨by dsimp only; decide, rfl,
    run.thread, run.low, run.high⟩, rfl, b.forget (fun _ m => m) (by simp [header]), r0, r3, r1,
    rfl⟩⟩

/-- The method loads its arguments after the call of grow. -/
theorem grown (b : Handles p H layout rs sp g depth I start first (saved link o src n) cost o 40
      (header ptr (len + n) room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferWrite)) (user : Canonical p)
    (run : Runs (here + 89) sp g s) (r0 : s.regs 0 = word len) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 107) sp g u ∧ u.regs 0 = o ∧
      u.regs 3 = src ∧ u.regs 1 = word n ∧ u.regs 2 = word len := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 107 run [known% b.stage.kept 64 8 (word n), known% b.stage.kept 56 8 src,
    known% b.stage.kept 48 8 o]
  exact ⟨b.stage.kept.get user 64 8 (by decide), b.stage.kept.get user 56 8 (by decide),
    b.stage.kept.get user 48 8 (by decide), by dsimp only; decide, _, .refl, rfl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl, r0⟩

/-- The method copies the input behind the old bytes, unless the input already
lies there. An empty input has no such place in a full slice. -/
theorem copies (b : Handles p H layout rs sp g depth I start first [(40, 8, link)] cost o 40
      (header ptr (len + n) room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferWrite)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 107) sp g s) (r0 : s.regs 0 = o) (r3 : s.regs 3 = src)
    (r1 : s.regs 1 = word n) (r2 : s.regs 2 = word len) (fits : len + n ≤ room)
    (small : room < 2 ^ 62) :
    CheckedArrives p s fun u => ∃ m j, j ≤ len ∧ (0 < n → j = len) ∧
      (Runs (here + 173) sp g u ∧ u.mem = m ∧
          Handles p H layout rs sp g depth I start first [(40, 8, link)] cost o 40
            (header ptr (len + n) room) m ∧ src = ptr + word j ∧ u.regs 6 = word n ∨
        Handles p H layout rs sp g depth I start first [(24, 8, word n), (40, 8, link)] cost o 40
            (header ptr (len + n) room) m ∧
          Enters btcdAMD64MemmoveBase (here + 168) sp g m u ∧ u.regs 0 = ptr + word j ∧
          u.regs 3 = src ∧ u.regs 1 = word n) := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0, r2, part% b 8 8 (word (len + n))]
  refine ⟨b.get user 8 8 (by decide), ?_⟩
  rw [ite_eq_right (under_words (by omega) (by omega))]
  go_step text run [r0, r1, r2, r3, b.front (x := ptr) (k := 8) (.head _),
    part% b 16 8 (word room)]
  refine ⟨b.top user 8 (by decide), b.get user 16 8 (by decide), ?_⟩
  have rest : word (len + n) - word len = word n := by
    rw [word_sub (by omega), Nat.add_sub_cancel_left]
  obtain ⟨j, le, most, mask⟩ : ∃ j, j ≤ len ∧ (0 < n → j = len) ∧
      word len &&& (word len - word room).sshiftRight 63 = word j := by
    rcases Nat.lt_or_eq_of_le (show len ≤ room by omega) with lt | rfl
    · exact ⟨len, le_rfl, fun _ => rfl, Tokenizer.slice_mask lt (by omega)⟩
    exact ⟨0, Nat.zero_le _, fun some => by omega, by simp [word]⟩
  rw [rest, mask, ite_eq_right (by simp)]
  refine ⟨rfl, rfl, ?_⟩
  change CheckedArrives p ⟨if (s.regs 3 == ptr + word j) = true then _ else _, _, _, _, _⟩ _
  rw [r3]
  by_cases same : src = ptr + word j
  · rw [ite_eq_left (by simpa using same)]
    exact ⟨by dsimp only; decide, _, .refl, _, j, le, most, .inl ⟨⟨by dsimp only; decide, run.stack,
      run.thread, run.low, run.high⟩, rfl, b, same, rfl⟩⟩
  rw [ite_eq_right (by simpa using same)]
  refine from_pc (a := here + 155#64) (by dsimp only; decide) ?_
  go_step text run []
  refine b.save user code 24 8 (x := word n) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  go_step text run [r3]
  exact ⟨b.stage.kept.below user deep, by dsimp only; decide, _, .refl, _, j, le, most, .inr ⟨b,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, r3, rfl⟩⟩

/-- The method returns the size of the input and no error. -/
theorem leaves (b : Handles p H layout rs sp g depth I start first [(40, 8, link)] cost o 40
      (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferWrite)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 173) sp g s) (r6 : s.regs 6 = word n) :
    CheckedArrives p s fun u => Runs link (sp + word 48) g u ∧ u.mem = s.mem ∧ u.regs 0 = word n ∧
      u.regs 3 = 0 ∧ u.regs 1 = 0 := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have ret : readLE s.mem (sp + 40#64) 8 = link := b.stage.kept.holds (40, 8, link) (by simp)
  go_step text run [ret, r6]
  exact ⟨b.stage.kept.get user 32 8 (by decide), b.stage.kept.get user 40 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩

/-- The method loads the size again after the copy. -/
theorem copied (b : Handles p H layout rs sp g depth I start first [(24, 8, word n), (40, 8, link)]
      cost o 40 (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferWrite)) (user : Canonical p)
    (run : Runs (here + 168) sp g s) :
    CheckedArrives p s fun u => Runs (here + 173) sp g u ∧ u.mem = s.mem ∧ u.regs 6 = word n := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 173 run [known% b.stage.kept 24 8 (word n)]
  exact ⟨b.stage.kept.get user 24 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.BufferWrite
