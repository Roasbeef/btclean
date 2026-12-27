import BtcLean.Impl.ISA.TaprootImages
import BtcLean.Impl.ISA.X86.GrowRun

/-!
  # The code of the method WriteByte of bytes.Buffer on x86-64

  The method extends the slice of the buffer by one byte, or it calls grow
  first. Then it stores its argument behind the old bytes.

  Checked claims:
  * Each block ends at the call of grow with the registers of that call, or at
    the return.
-/

namespace BtcLean.Impl.ISA.X86.BufferWriteByte

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed word_sub)
open BtcLean.Impl.ISA.X86.BufferGrow (header)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdAMD64BufferWriteByteBase

/-- The frame of the method and its two argument slots. -/
abbrev layout : Layout := ⟨24, 16⟩

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g link o ptr v : Word}
  {depth cost len room : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- A stored byte reads back as the low byte of the word. -/
theorem read_low (w a : Word) (q : Memory) : readLE (storeLE 1 q a w) a 1 = w &&& 0xff := by
  rw [readByte, storeLE]
  simp only [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_one, ↓reduceIte, Nat.mul_zero]
  bv_decide

/-- The method extends the slice, or it calls grow for one byte. -/
theorem opens (b : Handles p H layout rs sp g depth I start first [(24, 8, link)] cost o 40
      (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferWriteByte)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 24) g s) (r0 : s.regs 0 = o)
    (r3 : s.regs 3 = v) (fits : len ≤ room) (small : room < 2 ^ 62) :
    CheckedArrives p s fun u => ∃ m,
      (len + 1 ≤ room ∧ Runs (here + 84) sp g u ∧ u.mem = m ∧
          Handles p H layout rs sp g depth I start first [(24, 8, link)] cost o 40
            (header ptr (len + 1) room) m ∧
          u.regs 0 = o ∧ u.regs 3 = v ∧ u.regs 1 = word len) ∨
        room < len + 1 ∧ Handles p H layout rs sp g depth I start first
          [(40, 1, v &&& 0xff), (32, 8, o), (24, 8, link)] cost o 40 (header ptr len room) m ∧
        Enters btcdAMD64BufferGrowBase (here + 71) sp g m u ∧ u.regs 0 = o ∧
        u.regs 3 = word 1 := by
  have ex := code.1
  have h := b.stage.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 24 16 [(24, 8, link)]
  have b := b.turn h
  simp only [r0]
  refine b.fill user code 32 1 (x := 0) (of_decide_eq_true rfl) (by decide)
    (fun q => read_mark false _ q) fun _ b text => ?_
  go_step text run [r0, r3, part% b 8 8 (word len), part% b 16 8 (word room)]
  refine ⟨b.get user 8 8 (by decide), b.get user 16 8 (by decide), ?_⟩
  rw [word_sub fits]
  have order : (decide (BitVec.toInt (word (room - len)) ≤ 0) = true) ↔ room < len + 1 := by
    rw [decide_eq_true_eq, word_signed (by omega)]
    omega
  by_cases more : room < len + 1
  · rw [ite_eq_left (order.mpr more)]
    refine from_pc (a := here + 52#64) (by dsimp only; decide) ?_
    go_step text run [r0]
    refine b.save user code 32 8 (x := o) (of_decide_eq_true rfl) (by decide)
      (fun q => read_word _ _ q) fun _ b text => ?_
    go_step text run [r3]
    refine b.save user code 40 1 (x := v &&& 0xff) (of_decide_eq_true rfl) (by decide)
      (fun q => read_low _ _ q) fun _ b text => ?_
    go_step text run []
    exact ⟨b.stage.kept.below user deep, by dsimp only; decide, _, .refl, _, .inr ⟨more,
      b.forget (fun _ m => m) fun _ mem => .tail _ mem,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, r0, rfl⟩⟩
  rw [ite_eq_right (mt order.mp more)]
  have total : word len + 1 = word (len + 1) := (BitVec.ofNat_add ..).symm
  go_step text run [total]
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  go_step text run [r0]
  have b := b.forget (l' := [(24, 8, link)]) (F := [(0, 8, ptr), (16, 8, word room), (24, 8, 0)])
    (fun _ m => m) (by simp [header])
  refine b.fill user code 8 8 (x := word (len + 1)) (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ b text => ?_
  go_step text run []
  exact ⟨by dsimp only; decide, _, .refl, _, .inl ⟨by omega, ⟨by dsimp only; decide, rfl,
    run.thread, run.low, run.high⟩, rfl, b.forget (fun _ m => m) (by simp [header]), r0, r3, rfl⟩⟩

/-- The method loads its arguments after the call of grow. -/
theorem grown (b : Handles p H layout rs sp g depth I start first
      [(40, 1, v &&& 0xff), (32, 8, o), (24, 8, link)] cost o 40 (header ptr (len + 1) room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferWriteByte)) (user : Canonical p)
    (run : Runs (here + 71) sp g s) (r0 : s.regs 0 = word len) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 84) sp g u ∧ u.regs 0 = o ∧
      u.regs 3 = v &&& 0xff ∧ u.regs 1 = word len := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 84 run [known% b.stage.kept 40 1 (v &&& 0xff), known% b.stage.kept 32 8 o]
  exact ⟨b.stage.kept.get user 40 1 (by decide), b.stage.kept.get user 32 8 (by decide),
    by dsimp only; decide, _, .refl, rfl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, r0⟩

/-- The method stores the byte and returns no error. -/
theorem ends (b : Handles p H layout rs sp g depth I start first [(24, 8, link)] cost o 40
      (header ptr (len + 1) room) s.mem)
    (code : Linked p I start (here, btcdAMD64BufferWriteByte)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 84) sp g s) (r0 : s.regs 0 = o)
    (r3 : s.regs 3 = v) (r1 : s.regs 1 = word len) (fits : len + 1 ≤ room) (small : room < 2 ^ 62)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I ptr room s.mem) (mem : (ptr, room) ∈ rs)
    (apart : DisjointRead ptr room o 40) :
    CheckedArrives p s fun u => Runs link (sp + word 32) g u ∧
      Handles p H layout rs sp g depth I start first [(24, 8, link)] cost o 40
        (header ptr (len + 1) room) u.mem ∧
      u.mem = storeLE 1 s.mem (ptr + word len) v ∧ u.regs 0 = 0 := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0, r1, part% b 8 8 (word (len + 1))]
  refine ⟨b.get user 8 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not, word, BitVec.toNat_ofNat]
    omega)]
  go_step text run [r0, r3, r1, b.front (x := ptr) (k := 8) (.head _)]
  refine ⟨b.top user 8 (by decide), ?_⟩
  refine b.stage.store user code own mem len 1 rfl fits fun q eq stage e text => ?_
  have b2 : Handles p H layout rs sp g depth I start first [(24, 8, link)] (cost + 0) o 40
      (header ptr (len + 1) room) q :=
    { stage := stage
      own := b.own.after e.grown
      mine := b.mine
      holds := fun q one => (e.read ((Source.owned b.own).part q.1 q.2.1 (b.inside q one)).2.1
        (.single (apart.field _ _ (b.inside q one)))).trans (b.holds q one)
      inside := b.inside }
  have ret : readLE q (sp + 24#64) 8 = link := b2.stage.kept.holds (24, 8, link) (by simp)
  go_step text run [ret]
  exact ⟨b2.stage.kept.get user 16 8 (by decide), b2.stage.kept.get user 24 8 (by decide),
    canonical, ⟨rfl, rfl, run.thread, run.low, run.high⟩, b2, eq⟩

end BtcLean.Impl.ISA.X86.BufferWriteByte
