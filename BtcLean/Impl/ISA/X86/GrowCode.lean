import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.X86.BufferHead
import BtcLean.Impl.ISA.X86.GrowNeeds

/-!
  # The code of the method grow of bytes.Buffer on x86-64

  Write and WriteByte call grow if the slice of the buffer has no room for the
  new bytes. No byte of the buffer was read, so grow either allocates the first
  slice of 64 bytes or calls growSlice.

  Checked claims:
  * Each block ends at the next call with the registers of that call, or at the
    return.
-/

namespace BtcLean.Impl.ISA.X86.BufferGrow

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed word_sub)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64BufferGrowBase

/-- The frame of the method and its two argument slots. -/
abbrev layout : Layout := ⟨48, 16⟩

/-- The fields of a buffer without read bytes. -/
def header (ptr : Word) (len room : Nat) : Fields :=
  [(0, 8, ptr), (8, 8, word len), (16, 8, word room), (24, 8, 0)]

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g link o ptr a : Word}
  {depth cost len room n new : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The method loads the offset of the first unread byte, which is zero. -/
theorem opens (b : Handles p H layout rs sp g depth I start first [(48, 8, link)] cost o 40
      (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrow)) (user : Canonical p)
    (run : Runs here (sp + word 48) g s) (r0 : s.regs 0 = o) (r3 : s.regs 3 = word n) :
    CheckedArrives p s fun u => Runs (here + 63) sp g u ∧
      Handles p H layout rs sp g depth I start first [(48, 8, link)] cost o 40 (header ptr len room)
        u.mem ∧ u.regs 0 = o ∧ u.regs 3 = word n ∧ u.regs 2 = word len := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 48 40 [(48, 8, link)]
  have b := b.turn h
  simp only [r0, part% b 8 8 (word len), part% b 24 8 0]
  refine ⟨b.get user 8 8 (by decide), b.get user 24 8 (by decide), ?_⟩
  have whole : word len - 0 = word len := BitVec.sub_zero _
  rw [whole]
  by_cases none : word len = 0
  · rw [ite_eq_right (by simp [none])]
    go_step text run []
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, run.thread, run.low,
      run.high⟩, b, r0, r3, rfl⟩
  rw [ite_eq_left (by simpa using none)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, run.thread, run.low,
    run.high⟩, b, r0, r3, rfl⟩

/-- The slice has no room for the new bytes. -/
theorem misses (b : Handles p H layout rs sp g depth I start first [(48, 8, link)] cost o 40
      (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrow)) (user : Canonical p)
    (run : Runs (here + 63) sp g s) (r0 : s.regs 0 = o) (r3 : s.regs 3 = word n)
    (r2 : s.regs 2 = word len) (fits : len ≤ room) (short : room < len + n) (small : room < 2 ^ 62)
    (few : n < 2 ^ 62) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 118) sp g u ∧ u.regs 0 = o ∧
      u.regs 3 = word n ∧ u.regs 1 = word len ∧ u.regs 2 = word len ∧ u.regs 8 = word room := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0, r3, part% b 8 8 (word len), part% b 16 8 (word room)]
  refine ⟨b.get user 8 8 (by decide), b.get user 16 8 (by decide), ?_⟩
  rw [word_sub fits, ite_eq_left (by
    rw [decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, ⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, r0, r3, rfl, r2, rfl⟩

/-- The method saves its arguments. It asks for the first slice, or it goes on
to the growth of an existing slice. -/
theorem picks (b : Handles p H layout rs sp g depth I start first [(48, 8, link)] cost o 40
      (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrow)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 118) sp g s) (r0 : s.regs 0 = o) (r3 : s.regs 3 = word n)
    (r1 : s.regs 1 = word len) (r2 : s.regs 2 = word len) (r8 : s.regs 8 = word room)
    (few : n < 2 ^ 62) :
    CheckedArrives p s fun u => ∃ m, Handles p H layout rs sp g depth I start first
        [(64, 8, word n), (56, 8, o), (48, 8, link)] cost o 40 (header ptr len room) m ∧
      ((ptr = 0 ∧ n ≤ 64 ∧ Enters btcdAMD64MakeSliceBase (here + 438) sp g m u ∧
          u.regs 0 = btcdAMD64ByteTypeBase ∧ u.regs 3 = word n ∧ u.regs 1 = 64) ∨
        Runs (here + 146) sp g u ∧ u.mem = m ∧ u.regs 0 = o ∧ u.regs 3 = word n ∧
          u.regs 1 = word len ∧ u.regs 2 = word len ∧ u.regs 8 = word room ∧ u.regs 6 = ptr) := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  refine b.save user code 56 8 (x := o) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  go_step text run [r3]
  refine b.save user code 64 8 (x := word n) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  go_step text run [r0, b.front (x := ptr) (k := 8) (.head _)]
  refine ⟨b.top user 8 (by decide), ?_⟩
  by_cases none : ptr = 0
  · rw [ite_eq_right (by simp [none])]
    go_step text run [r3]
    have order : (decide (BitVec.toInt (word n) ≤ BitVec.toInt (64 : Word)) = true) ↔ n ≤ 64 := by
      rw [decide_eq_true_eq, word_signed (by omega), show BitVec.toInt (64 : Word) = 64 from rfl]
      omega
    by_cases low : n ≤ 64
    · rw [ite_eq_left (order.mpr low)]
      refine from_pc (a := here + 421#64) (by dsimp only; decide) ?_
      go_step text run []
      exact ⟨b.stage.kept.below user deep, by dsimp only; decide, _, .refl, _, b, .inl ⟨none, low,
        ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
        by change _ + _ = _; decide, r3, rfl⟩⟩
    rw [ite_eq_right (mt order.mp low)]
    exact ⟨by dsimp only; decide, _, .refl, _, b, .inr ⟨⟨by dsimp only; decide, run.stack,
      run.thread, run.low, run.high⟩, rfl, r0, r3, r1, r2, r8, rfl⟩⟩
  rw [ite_eq_left (by simpa using none)]
  exact ⟨by dsimp only; decide, _, .refl, _, b, .inr ⟨⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, rfl, r0, r3, r1, r2, r8, rfl⟩⟩

/-- The method calls growSlice with the whole slice. The new bytes never fit
behind the unread bytes, because no byte was read. -/
theorem asks (b : Handles p H layout rs sp g depth I start first
      [(64, 8, word n), (56, 8, o), (48, 8, link)] cost o 40 (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrow)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 146) sp g s) (r0 : s.regs 0 = o) (r3 : s.regs 3 = word n)
    (r1 : s.regs 1 = word len) (r2 : s.regs 2 = word len) (r8 : s.regs 8 = word room)
    (r6 : s.regs 6 = ptr) (fits : len ≤ room) (short : room < len + n) (small : room < 2 ^ 60)
    (few : n < 2 ^ 60) :
    CheckedArrives p s fun u => ∃ m, Handles p H layout rs sp g depth I start first
        [(32, 8, word len), (64, 8, word n), (56, 8, o), (48, 8, link)] cost o 40
        (header ptr len room) m ∧
      Enters btcdAMD64BufferGrowSliceBase (here + 335) sp g m u ∧ u.regs 0 = ptr ∧
      u.regs 3 = word len ∧ u.regs 1 = word room ∧ u.regs 7 = word n := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r2]
  refine b.save user code 32 8 (x := word len) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  go_step text run [r3, r8, r2]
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
  refine from_pc (a := here + 249#64) (by dsimp only; decide) ?_
  go_step text run [r3, r8]
  have most : (9223372036854775807 : Word) - (word n + word room) =
      word (9223372036854775807 - (n + room)) := by
    rw [show word n + word room = word (n + room) from (BitVec.ofNat_add ..).symm]
    exact word_sub (n := 9223372036854775807) (by omega)
  rw [most, ite_eq_right (by
    rw [decide_eq_true_eq, word_signed (by omega), word_signed (by omega)]
    omega)]
  go_step text run [r0, r1, part% b 24 8 0]
  refine ⟨b.get user 24 8 (by decide), ?_⟩
  rw [ite_eq_right (by simp)]
  go_step text run [r3, r1, r6]
  exact ⟨b.stage.kept.below user deep, by dsimp only; decide, _, .refl, _, b,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (congrArg (· + ptr) BitVec.and_zero).trans (BitVec.zero_add ptr), BitVec.sub_zero _,
    BitVec.sub_zero _, rfl⟩

/-- The method stores the larger slice in the buffer. -/
theorem installs (b : Handles p H layout rs sp g depth I start first
      [(32, 8, word len), (64, 8, word n), (56, 8, o), (48, 8, link)] cost o 40 [] s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrow)) (user : Canonical p)
    (barrier : Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4)
    (off : readLE start btcdAMD64Barrier 4 = 0) (run : Runs (here + 335) sp g s)
    (r0 : s.regs 0 = a) (r3 : s.regs 3 = word len) (r1 : s.regs 1 = word new) :
    CheckedArrives p s fun u => Runs (here + 375) sp g u ∧
      Handles p H layout rs sp g depth I start first
        [(32, 8, word len), (64, 8, word n), (56, 8, o), (48, 8, link)] cost o 40
        [(0, 8, a), (16, 8, word new)] u.mem ∧ u.regs 2 = o := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% b.stage.kept 56 8 o, r3]
  refine ⟨b.stage.kept.get user 56 8 (by decide), ?_⟩
  refine b.fill user code 8 8 (x := word len) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  have b := b.forget (F := []) (fun _ m => m) nofun
  go_step text run [r1]
  refine b.fill user code 16 8 (x := word new) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  have quiet := (b.stage.kept.frame.read (barrier.mono fun _ x => x.2)).trans off
  have flag := user.read (barrier.mono fun _ x => x.1)
  go_step text run []
  rw [show here + 11127664#64 = btcdAMD64Barrier by decide]
  refine ⟨flag, ?_⟩
  rw [quiet, ite_eq_left (by decide)]
  refine from_pc (a := here + 372#64) (by dsimp only; decide) ?_
  go_step text run [r0]
  refine b.fillBase user code 8 (x := a) (of_decide_eq_true rfl) (by decide)
    (fun q => Scan.read_eight _ _ _) fun _ b text => ?_
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, b, rfl⟩

/-- The slice ends behind the new bytes. The method returns the index of the
first of them. -/
theorem fills (b : Handles p H layout rs sp g depth I start first
      [(32, 8, word len), (64, 8, word n), (56, 8, o), (48, 8, link)] cost o 40
      [(0, 8, a), (16, 8, word new)] s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrow)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 375) sp g s) (r2 : s.regs 2 = o)
    (fits : len + n ≤ new) (small : new < 2 ^ 63) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧
      Handles p H layout rs sp g depth I start first [(48, 8, link)] cost o 40
        (header a (len + n) new) u.mem ∧ u.regs 0 = word len := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r2, known% b.stage.kept 32 8 (word len), known% b.stage.kept 64 8 (word n)]
  refine ⟨b.stage.kept.get user 32 8 (by decide), b.stage.kept.get user 64 8 (by decide), ?_⟩
  refine b.fill user code 24 8 (x := 0) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  go_step text run [part% b 16 8 (word new)]
  have total : word n + word len = word (len + n) := by
    rw [Nat.add_comm]
    exact (BitVec.ofNat_add ..).symm
  refine ⟨b.get user 16 8 (by decide), ?_⟩
  rw [total, ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  go_step text run []
  refine b.fill user code 8 8 (x := word (len + n)) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  have ret : readLE _ (sp + 48#64) 8 = link := b.stage.kept.holds (48, 8, link) (by simp)
  go_step text run [ret]
  refine ⟨b.stage.kept.get user 40 8 (by decide), b.stage.kept.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, b.forget (by simp) fun q mem => ?_⟩
  simp only [header, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

/-- The method stores the first slice in the buffer and returns the index zero. -/
theorem starts (b : Handles p H layout rs sp g depth I start first
      [(64, 8, word n), (56, 8, o), (48, 8, link)] cost o 40 [(24, 8, 0)] s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrow)) (user : Canonical p)
    (barrier : Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4)
    (off : readLE start btcdAMD64Barrier 4 = 0) (run : Runs (here + 438) sp g s)
    (r0 : s.regs 0 = a) :
    CheckedArrives p s fun u => Runs (here + 487) sp g u ∧
      Handles p H layout rs sp g depth I start first [(48, 8, link)] cost o 40
        [(0, 8, a), (16, 8, 64), (8, 8, word n), (24, 8, 0)] u.mem := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% b.stage.kept 64 8 (word n), known% b.stage.kept 56 8 o]
  refine ⟨b.stage.kept.get user 64 8 (by decide), b.stage.kept.get user 56 8 (by decide), ?_⟩
  have b := b.forget (l' := [(48, 8, link)]) (by simp) fun _ m => m
  refine b.fill user code 8 8 (x := word n) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  go_step text run []
  refine b.fill user code 16 8 (x := 64) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  have quiet := (b.stage.kept.frame.read (barrier.mono fun _ x => x.2)).trans off
  have flag := user.read (barrier.mono fun _ x => x.1)
  go_step text run []
  rw [show here + 11127664#64 = btcdAMD64Barrier by decide]
  refine ⟨flag, ?_⟩
  rw [quiet, ite_eq_left (by decide)]
  refine from_pc (a := here + 484#64) (by dsimp only; decide) ?_
  go_step text run [r0]
  refine b.fillBase user code 8 (x := a) (of_decide_eq_true rfl) (by decide)
    (fun q => Scan.read_eight _ _ _) fun _ b text => ?_
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, b⟩

/-- The first slice holds no old byte, so the method returns the index zero. -/
theorem returns (b : Handles p H layout rs sp g depth I start first [(48, 8, link)] cost o 40
      [(0, 8, a), (16, 8, 64), (8, 8, word n), (24, 8, 0)] s.mem)
    (code : Linked p I start (here, btcdAMD64BufferGrow)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 487) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧
      Handles p H layout rs sp g depth I start first [(48, 8, link)] cost o 40 (header a (0 + n) 64)
        u.mem ∧ u.regs 0 = word 0 := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have ret : readLE s.mem (sp + 48#64) 8 = link := b.stage.kept.holds (48, 8, link) (by simp)
  go_step text run [ret]
  refine ⟨b.stage.kept.get user 40 8 (by decide), b.stage.kept.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, ?_⟩
  refine b.forget (fun _ m => m) fun q mem => ?_
  rw [Nat.zero_add] at mem
  simp only [header, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto

end BtcLean.Impl.ISA.X86.BufferGrow
