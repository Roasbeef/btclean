import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.GrowImages
import BtcLean.Impl.ISA.GrownBuffer
import BtcLean.Impl.ISA.RV64.BufferHead
import BtcLean.Impl.ISA.SegwitImages

/-!
  # The blocks of the method Write of bytes.Buffer on RV64

  The method extends the slice of the buffer, or it calls grow. Then it copies the
  input behind the old bytes and returns the size of the input and no error.

  Checked claims:
  * The slice has room for the input when the method copies.
  * The address of the copy lies behind the old bytes.
-/

namespace BtcLean.Impl.ISA.RV64.BufferWrite

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.BufferGrow (header)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed word_sub)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64BufferWriteBase

/-- The frame of the method and its four argument slots. -/
abbrev layout : Layout := ⟨40, 32⟩

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g link o ptr src : Word}
  {depth cost len room n : Nat} {I : Word → Prop} {start first : Memory} {s : State}

local notation "On" => fun l E => Handles p H layout rs sp g depth I start first l cost o 40 E

/-- A cleared byte reads back as zero. -/
theorem read_zero (a : Word) (q : Memory) : readLE (storeLE 1 q a 0) a 1 = 0 := by
  simp [readLE, storeLE]

/-- The method extends the slice, or it calls grow. -/
theorem opens (b : On [] (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferWrite)) (run : Runs here (sp + word 40) g s)
    (back : s.regs 1 = link) (r10 : s.regs 10 = o) (r11 : s.regs 11 = src)
    (r12 : s.regs 12 = word n) (fits : len ≤ room) (small : room < 2 ^ 62) (few : n < 2 ^ 62) :
    CheckedArrives p s fun u =>
      (len + n ≤ room ∧ Runs (here + 100) sp g u ∧
          On [(0, 8, link)] (header ptr (len + n) room) u.mem ∧
          u.regs 10 = o ∧ u.regs 11 = src ∧ u.regs 12 = word n ∧ u.regs 5 = word len) ∨
        room < len + n ∧
          On [(64, 8, word n), (56, 8, src), (48, 8, o), (0, 8, link)] (header ptr len room) u.mem ∧
          Enters btcdRV64BufferGrowBase (here + 92) sp g u.mem u ∧ u.regs 10 = o ∧
          u.regs 11 = word n := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  head_open code b text run 40 40 back
  rv_step text run [r11]
  head_put code b text 56 src
  rv_step text run [r10]
  refine b.fill code 32 1 (x := 0) (of_decide_eq_true rfl) (by decide) (by decide) (by decide)
    (fun q => read_zero _ q) fun _ b text => ?_
  rv_step text run [r10, r12, part% b 8 8 (word len), part% b 16 8 (word room)]
  refine ⟨b.get 8 8 (by decide) rfl (by decide), b.get 16 8 (by decide) rfl (by decide), ?_⟩
  have order : (decide (BitVec.toInt (word (room - len)) < BitVec.toInt (word n)) = true) ↔
      room < len + n := by
    rw [decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega
  rw [word_sub fits]
  by_cases more : room < len + n
  · rw [ite_eq_left (order.mpr more)]
    refine from_pc (a := here + 80#64) rfl ?_
    rv_step text run [r10]
    head_put code b text 48 o
    rv_step text run [r11]
    have b := b.forget (l' := [(48, 8, o), (0, 8, link)]) (F := header ptr len room) (by simp)
      fun _ mem => .tail _ mem
    head_put code b text 56 src
    rv_step text run [r12]
    head_put code b text 64 (word n)
    rv_step text run [r12]
    exact ⟨_, .refl, .inr ⟨more, b, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, r10,
      rfl⟩⟩
  rw [ite_eq_right (mt order.mp more)]
  refine from_pc (a := here + 64#64) rfl ?_
  have total : word len + word n = word (len + n) := (BitVec.ofNat_add ..).symm
  rv_step text run [r12, total]
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  refine from_pc (a := here + 72#64) rfl ?_
  rv_step text run [r10]
  have b := b.forget (l' := [(0, 8, link)]) (F := [(0, 8, ptr), (16, 8, word room), (24, 8, 0)])
    (by simp) (by simp [header])
  head_fill code b text 8 (word (len + n))
  rv_step text run []
  exact ⟨_, .refl, .inl ⟨by omega, ⟨by dsimp only; decide, rfl, run.thread⟩,
    b.forget (fun _ m => m) (by simp [header]), r10, r11, r12, rfl⟩⟩

/-- The method loads its arguments after the call of grow. -/
theorem grown (b : On [(64, 8, word n), (56, 8, src), (48, 8, o), (0, 8, link)]
      (header ptr (len + n) room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferWrite)) (run : Runs (here + 92) sp g s)
    (r10 : s.regs 10 = word len) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 100) sp g u ∧ u.regs 10 = o ∧
      u.regs 11 = src ∧ u.regs 12 = word n ∧ u.regs 5 = word len := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 100 run [known% b 64 8 (word n), known% b 56 8 src, known% b 48 8 o, r10]
  exact ⟨b.stage.kept.load 56 (by decide) rfl, b.stage.kept.load 64 (by decide) rfl,
    b.stage.kept.load 48 (by decide) rfl, _, .refl, rfl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl,
    rfl, rfl⟩

/-- The method copies the input behind the old bytes, unless the input already
lies there. An empty input has no such place in a full slice. -/
theorem copies (b : On [(0, 8, link)] (header ptr (len + n) room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferWrite)) (run : Runs (here + 100) sp g s)
    (r10 : s.regs 10 = o) (r11 : s.regs 11 = src) (r12 : s.regs 12 = word n)
    (r5 : s.regs 5 = word len) (fits : len + n ≤ room) (small : room < 2 ^ 62) :
    CheckedArrives p s fun u => ∃ j, j ≤ len ∧ (0 < n → j = len) ∧
      (Runs (here + 150) sp g u ∧ On [(0, 8, link)] (header ptr (len + n) room) u.mem ∧
          src = ptr + word j ∧ u.regs 12 = word n ∨
        On [(32, 8, word n), (0, 8, link)] (header ptr (len + n) room) u.mem ∧
          Enters btcdRV64MemmoveBase (here + 148) sp g u.mem u ∧ u.regs 10 = ptr + word j ∧
          u.regs 11 = src ∧ u.regs 12 = word n) := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10, r5, part% b 8 8 (word (len + n))]
  refine ⟨b.get 8 8 (by decide) rfl (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  refine from_pc (a := here + 108#64) rfl ?_
  rv_step text run [r10, r5, r12, b.front (x := ptr) (k := 8) (.head _), part% b 16 8 (word room)]
  refine ⟨b.top 8 (by decide) (by decide), b.get 16 8 (by decide) rfl (by decide), ?_⟩
  have rest : word (len + n) - word len = word n := by
    rw [word_sub (by omega), Nat.add_sub_cancel_left]
  obtain ⟨j, le, most, mask⟩ : ∃ j, j ≤ len ∧ (0 < n → j = len) ∧
      word len &&& (word len - word room).sshiftRight 63 = word j := by
    rcases Nat.lt_or_eq_of_le (show len ≤ room by omega) with lt | rfl
    · exact ⟨len, le_rfl, fun _ => rfl, Tokenizer.slice_mask lt (by omega)⟩
    exact ⟨0, Nat.zero_le _, fun some => by omega, by simp [word]⟩
  rw [rest, mask, ite_eq_right (by simp)]
  refine from_pc (a := here + 136#64) rfl ?_
  rv_step text run [r11]
  by_cases same : src = ptr + word j
  · rw [ite_eq_left (by simp [same])]
    exact ⟨_, .refl, j, le, most, .inl ⟨⟨rfl, run.stack, run.thread⟩, b, same, rfl⟩⟩
  rw [ite_eq_right (by simpa using Ne.symm same)]
  refine from_pc (a := here + 142#64) rfl ?_
  rv_step text run []
  head_put code b text 32 (word n)
  rv_step text run []
  exact ⟨_, .refl, j, le, most, .inr ⟨b, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl,
    rfl⟩, rfl, r11, rfl⟩⟩

/-- The method returns the size of the input and no error. -/
theorem leaves (b : On [(0, 8, link)] (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferWrite)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 150) sp g s) (r12 : s.regs 12 = word n) :
    CheckedArrives p s fun u => Runs link (sp + word 40) g u ∧ u.mem = s.mem ∧
      u.regs 10 = word n ∧ u.regs 11 = 0 ∧ u.regs 12 = 0 := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  have ⟨saved, access⟩ := b.stage.kept.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run [r12, saved, even]
  exact ⟨access, ⟨rfl, rfl, run.thread⟩, trivial, trivial, trivial⟩

/-- The method loads the size again after the copy. -/
theorem copied (b : On [(32, 8, word n), (0, 8, link)] (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferWrite)) (run : Runs (here + 148) sp g s) :
    CheckedArrives p s fun u => Runs (here + 150) sp g u ∧ u.mem = s.mem ∧
      u.regs 12 = word n := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 150 run [known% b 32 8 (word n)]
  exact ⟨b.stage.kept.load 32 (by decide) rfl, _, .refl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.BufferWrite
