import BtcLean.Impl.ISA.GrownBuffer
import BtcLean.Impl.ISA.RV64.BufferHead
import BtcLean.Impl.ISA.RV64.GrowNeeds

/-!
  # The code of the method grow of bytes.Buffer on RV64

  Write and WriteByte call grow if the slice of the buffer has no room for the
  new bytes. No byte of the buffer was read, so grow either allocates the first
  slice of 64 bytes or calls growSlice.

  Checked claims:
  * Each block ends at the next call with the registers of that call, or at the
    return.
-/

namespace BtcLean.Impl.ISA.RV64.BufferGrow

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.BufferGrow (header)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed word_sub)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64BufferGrowBase

/-- The frame of the method and its two argument slots. -/
abbrev layout : Layout := ⟨48, 16⟩

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g link o ptr a : Word}
  {depth cost len room n new : Nat} {I : Word → Prop} {start first : Memory} {s : State}

local notation "On" => fun l E => Handles p H layout rs sp g depth I start first l cost o 40 E

/-- The method loads the offset of the first unread byte, which is zero. -/
theorem opens (b : On [] (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrow)) (run : Runs here (sp + word 48) g s)
    (back : s.regs 1 = link) (r10 : s.regs 10 = o) (r11 : s.regs 11 = word n) :
    CheckedArrives p s fun u => Runs (here + 68) sp g u ∧
      On [(0, 8, link)] (header ptr len room) u.mem ∧ u.regs 10 = o ∧ u.regs 11 = word n ∧
      u.regs 7 = word len := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  head_open code b text run 48 48 back
  have whole : word len - 0 = word len := BitVec.sub_zero _
  rv_step text run [r10, part% b 8 8 (word len), part% b 24 8 0, whole]
  refine ⟨b.get 8 8 (by decide) rfl (by decide), b.get 24 8 (by decide) rfl (by decide), ?_⟩
  by_cases none : word len = 0
  · rw [ite_eq_right (by simp [none])]
    refine from_pc (a := here + 50#64) rfl ?_
    rv_step text run []
    exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, b, r10, r11, rfl⟩
  rw [ite_eq_left (by simpa using none)]
  exact ⟨_, .refl, ⟨rfl, rfl, run.thread⟩, b, r10, r11, rfl⟩

/-- The slice has no room for the new bytes. -/
theorem misses (b : On [(0, 8, link)] (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrow)) (run : Runs (here + 68) sp g s)
    (r10 : s.regs 10 = o) (r11 : s.regs 11 = word n) (r7 : s.regs 7 = word len) (fits : len ≤ room)
    (short : room < len + n) (small : room < 2 ^ 62) (few : n < 2 ^ 62) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 108) sp g u ∧ u.regs 10 = o ∧
      u.regs 11 = word n ∧ u.regs 5 = word len ∧ u.regs 6 = word room ∧ u.regs 7 = word len := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10, r11, part% b 8 8 (word len), part% b 16 8 (word room)]
  refine ⟨b.get 8 8 (by decide) rfl (by decide), b.get 16 8 (by decide) rfl (by decide), ?_⟩
  rw [word_sub fits, ite_eq_left (by
    rw [decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega)]
  exact ⟨_, .refl, rfl, ⟨rfl, run.stack, run.thread⟩, r10, r11, rfl, rfl, r7⟩

/-- The method saves its arguments. It asks for the first slice, or it goes on
to the growth of an existing slice. -/
theorem picks (b : On [(0, 8, link)] (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrow)) (run : Runs (here + 108) sp g s)
    (r10 : s.regs 10 = o) (r11 : s.regs 11 = word n) (r5 : s.regs 5 = word len)
    (r6 : s.regs 6 = word room) (r7 : s.regs 7 = word len) (few : n < 2 ^ 62) :
    CheckedArrives p s fun u =>
      On [(64, 8, word n), (56, 8, o), (0, 8, link)] (header ptr len room) u.mem ∧
      ((ptr = 0 ∧ n ≤ 64 ∧ Enters btcdRV64MakeSliceBase (here + 344) sp g u.mem u ∧
          u.regs 10 = btcdRV64ByteTypeBase ∧ u.regs 11 = word n ∧ u.regs 12 = word 64) ∨
        Runs (here + 126) sp g u ∧ u.regs 10 = o ∧ u.regs 11 = word n ∧ u.regs 5 = word len ∧
          u.regs 6 = word room ∧ u.regs 7 = word len ∧ u.regs 8 = ptr) := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10]
  head_put code b text 56 o
  rv_step text run [r11]
  head_put code b text 64 (word n)
  rv_step text run [r10, b.front (x := ptr) (k := 8) (.head _)]
  refine ⟨b.top 8 (by decide) (by decide), ?_⟩
  by_cases none : ptr = 0
  · rw [ite_eq_right (by simp [none])]
    refine from_pc (a := here + 118#64) rfl ?_
    rv_step text run [r11]
    have order : (decide (BitVec.toInt (word n) ≤ BitVec.toInt (64 : Word)) = true) ↔ n ≤ 64 := by
      rw [decide_eq_true_eq, word_signed (by omega), show BitVec.toInt (64 : Word) = 64 from rfl]
      omega
    by_cases low : n ≤ 64
    · rw [ite_eq_left (order.mpr low)]
      refine from_pc (a := here + 330#64) rfl ?_
      rv_step text run []
      exact ⟨_, .refl, b, .inl ⟨none, low, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl,
        rfl⟩, by change _ + _ = _; decide, r11, rfl⟩⟩
    rw [ite_eq_right (mt order.mp low)]
    exact ⟨_, .refl, b, .inr ⟨⟨rfl, run.stack, run.thread⟩, r10, r11, r5, r6, r7, rfl⟩⟩
  rw [ite_eq_left (by simpa using none)]
  exact ⟨_, .refl, b, .inr ⟨⟨rfl, run.stack, run.thread⟩, r10, r11, r5, r6, r7, rfl⟩⟩

/-- The method calls growSlice with the whole slice. The new bytes never fit
behind the unread bytes, because no byte was read. -/
theorem asks (b : On [(64, 8, word n), (56, 8, o), (0, 8, link)] (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrow)) (run : Runs (here + 126) sp g s)
    (r10 : s.regs 10 = o) (r11 : s.regs 11 = word n) (r5 : s.regs 5 = word len)
    (r6 : s.regs 6 = word room) (r7 : s.regs 7 = word len) (r8 : s.regs 8 = ptr) (fits : len ≤ room)
    (short : room < len + n) (small : room < 2 ^ 60) (few : n < 2 ^ 60) :
    CheckedArrives p s fun u =>
      On [(40, 8, word len), (64, 8, word n), (56, 8, o), (0, 8, link)] (header ptr len room)
        u.mem ∧
      Enters btcdRV64BufferGrowSliceBase (here + 252) sp g u.mem u ∧ u.regs 10 = ptr ∧
      u.regs 11 = word len ∧ u.regs 12 = word room ∧ u.regs 13 = word n := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r7]
  head_put code b text 40 (word len)
  rv_step text run [r6, r7, r11]
  have half : word room >>> 1 = word (room / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  have gap : (word (room / 2) - word len).toInt = (room / 2 : Nat) - (len : Int) := by
    rw [BitVec.toInt_sub, word_signed (by omega), word_signed (by omega)]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [half, ite_eq_left (by
    rw [decide_eq_true_eq, gap, word_signed (by omega)]
    omega)]
  refine from_pc (a := here + 196#64) rfl ?_
  have large : (-1 : Word) >>> 1 = word (2 ^ 63 - 1) := by decide
  have sum : word n + word room = word (n + room) := (BitVec.ofNat_add ..).symm
  rv_step text run [r6, r11]
  rw [large, sum, word_sub (by omega), ite_eq_right (by
    rw [decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega)]
  refine from_pc (a := here + 212#64) rfl ?_
  rv_step text run [r10, r5, part% b 24 8 0]
  refine ⟨b.get 24 8 (by decide) rfl (by decide), ?_⟩
  rw [ite_eq_right (by simp)]
  refine from_pc (a := here + 218#64) rfl ?_
  have gone (x : Word) : x &&& 0 = 0 := BitVec.and_zero
  have whole (x : Word) : x - 0 = x := BitVec.sub_zero x
  have same (x : Word) : x + 0 = x := BitVec.add_zero x
  rv_step text run [r5, r6, r8, r11, gone, whole, same]
  exact ⟨_, .refl, b, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩, rfl, rfl, rfl,
    rfl⟩

/-- The method stores the larger slice in the buffer. -/
theorem installs (b : On [(40, 8, word len), (64, 8, word n), (56, 8, o), (0, 8, link)] [] s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrow)) (quiet : Method.Quiet p I start)
    (run : Runs (here + 252) sp g s) (r10 : s.regs 10 = a) (r11 : s.regs 11 = word len)
    (r12 : s.regs 12 = word new) :
    CheckedArrives p s fun u => Runs (here + 294) sp g u ∧
      On [(40, 8, word len), (64, 8, word n), (56, 8, o), (0, 8, link)]
        [(0, 8, a), (16, 8, word new)] u.mem ∧ u.regs 5 = o := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [known% b 56 8 o, r11]
  refine ⟨b.stage.kept.load 56 (by decide) rfl, ?_⟩
  head_fill code b text 8 (word len)
  have b := b.forget (F := []) (fun _ m => m) nofun
  rv_step text run [r12]
  head_fill code b text 16 (word new)
  rv_step text run []
  rw [show here + (262#64 + (10047488 + -422)) = btcdRV64Barrier by decide,
    quiet.now b.stage.kept.frame, ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  refine from_pc (a := here + 290#64) rfl ?_
  rv_step text run [r10]
  refine b.fillBase code 8 (x := a) (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => Method.read_word _ _ q) fun _ b text => ?_
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, b, rfl⟩

/-- The slice ends behind the new bytes. The method returns the index of the
first of them. -/
theorem fills (b : On [(40, 8, word len), (64, 8, word n), (56, 8, o), (0, 8, link)]
      [(0, 8, a), (16, 8, word new)] s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrow)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 294) sp g s) (r5 : s.regs 5 = o) (fits : len + n ≤ new)
    (small : new < 2 ^ 63) :
    CheckedArrives p s fun u => Runs link (sp + word 48) g u ∧
      On [(0, 8, link)] (header a (len + n) new) u.mem ∧ u.regs 10 = word len := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r5, known% b 40 8 (word len), known% b 64 8 (word n)]
  refine ⟨b.stage.kept.load 40 (by decide) rfl, b.stage.kept.load 64 (by decide) rfl, ?_⟩
  head_fill code b text 24 0
  have total : word n + word len = word (len + n) := by
    rw [Nat.add_comm]
    exact (BitVec.ofNat_add ..).symm
  rv_step text run [part% b 16 8 (word new), total]
  refine ⟨b.get 16 8 (by decide) rfl (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  refine from_pc (a := here + 316#64) rfl ?_
  rv_step text run []
  head_fill code b text 8 (word (len + n))
  have ⟨saved, access⟩ := b.stage.kept.saved (link := link) (by field_mem)
  rv_step text run [saved, even]
  refine ⟨access, ⟨rfl, rfl, run.thread⟩, b.forget (by simp) fun q mem => ?_, trivial⟩
  simp only [header, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

/-- The method stores the first slice in the buffer and returns the index zero. -/
theorem starts (b : On [(64, 8, word n), (56, 8, o), (0, 8, link)] [(24, 8, 0)] s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrow)) (quiet : Method.Quiet p I start)
    (run : Runs (here + 344) sp g s) (r10 : s.regs 10 = a) :
    CheckedArrives p s fun u => Runs (here + 392) sp g u ∧
      On [(0, 8, link)] [(0, 8, a), (16, 8, word 64), (8, 8, word n), (24, 8, 0)] u.mem := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [known% b 64 8 (word n), known% b 56 8 o]
  refine ⟨b.stage.kept.load 64 (by decide) rfl, b.stage.kept.load 56 (by decide) rfl, ?_⟩
  head_forget b [(0, 8, link)] [(24, 8, 0)]
  head_fill code b text 8 (word n)
  rv_step text run []
  head_fill code b text 16 (word 64)
  rv_step text run []
  rw [show here + (360#64 + (10047488 + -520)) = btcdRV64Barrier by decide,
    quiet.now b.stage.kept.frame, ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  refine from_pc (a := here + 388#64) rfl ?_
  rv_step text run [r10]
  refine b.fillBase code 8 (x := a) (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => Method.read_word _ _ q) fun _ b text => ?_
  exact ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, b⟩

/-- The first slice holds no old byte, so the method returns the index zero. -/
theorem returns (b : On [(0, 8, link)] [(0, 8, a), (16, 8, word 64), (8, 8, word n), (24, 8, 0)]
      s.mem)
    (code : Linked p I start (here, btcdRV64BufferGrow)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 392) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 48) g u ∧
      On [(0, 8, link)] (header a (0 + n) 64) u.mem ∧ u.regs 10 = word 0 := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  have ⟨saved, access⟩ := b.stage.kept.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run [saved, even]
  refine ⟨access, ⟨rfl, rfl, run.thread⟩, b.forget (fun _ m => m) fun q mem => ?_, trivial⟩
  rw [Nat.zero_add] at mem
  simp only [header, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

end BtcLean.Impl.ISA.RV64.BufferGrow
