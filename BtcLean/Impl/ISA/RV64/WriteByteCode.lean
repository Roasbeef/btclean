import BtcLean.Impl.ISA.RV64.WriteCode

/-!
  # The blocks of the method WriteByte of bytes.Buffer on RV64

  The method extends the slice of the buffer by one byte, or it calls grow. Then it
  stores the byte behind the old ones and returns no error.

  Checked claims:
  * The slice has room for the byte when the method stores it.
-/

namespace BtcLean.Impl.ISA.RV64.BufferWriteByte

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE)
open BtcLean.Impl.ISA.BufferGrow (header)
open BtcLean.Impl.ISA.RV64.Buffer
open BtcLean.Impl.ISA.RV64.BufferWrite (read_zero)
open BtcLean.Impl.ISA.RV64.Method (Enters Kept Layout Runs from_pc)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed word_sub)

set_option maxRecDepth 32768

/-- The linked address of the method. -/
abbrev here : Word := btcdRV64BufferWriteByteBase

/-- The frame of the method and its two argument slots. -/
abbrev layout : Layout := ⟨24, 16⟩

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g link o ptr v : Word}
  {depth cost len room : Nat} {I : Word → Prop} {start first : Memory} {s : State}

local notation "On" => fun l E => Handles p H layout rs sp g depth I start first l cost o 40 E

/-- A stored byte reads back as the low byte of the register. -/
theorem read_low (a w : Word) (q : Memory) : readLE (storeLE 1 q a w) a 1 = w &&& 0xff := by
  simp only [readLE, storeLE]
  bv_decide

/-- The method extends the slice, or it calls grow for one byte. -/
theorem opens (b : On [] (header ptr len room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferWriteByte)) (run : Runs here (sp + word 24) g s)
    (back : s.regs 1 = link) (r10 : s.regs 10 = o) (r11 : s.regs 11 = v) (fits : len ≤ room)
    (small : room < 2 ^ 62) :
    CheckedArrives p s fun u =>
      (len + 1 ≤ room ∧ Runs (here + 92) sp g u ∧
          On [(0, 8, link)] (header ptr (len + 1) room) u.mem ∧
          u.regs 10 = o ∧ u.regs 11 = v ∧ u.regs 5 = word len) ∨
        room < len + 1 ∧ On [(40, 1, v &&& 0xff), (32, 8, o), (0, 8, link)]
          (header ptr len room) u.mem ∧
        Enters btcdRV64BufferGrowBase (here + 84) sp g u.mem u ∧ u.regs 10 = o ∧
        u.regs 11 = word 1 := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  head_open code b text run 24 24 back
  rv_step text run [r10]
  refine b.fill code 32 1 (x := 0) (of_decide_eq_true rfl) (by decide) (by decide) (by decide)
    (fun q => read_zero _ q) fun _ b text => ?_
  rv_step text run [r10, part% b 8 8 (word len), part% b 16 8 (word room)]
  refine ⟨b.get 8 8 (by decide) rfl (by decide), b.get 16 8 (by decide) rfl (by decide), ?_⟩
  rw [word_sub fits]
  have order : (decide (BitVec.toInt (word (room - len)) ≤ BitVec.toInt (0 : Word)) = true) ↔
      room < len + 1 := by
    rw [decide_eq_true_eq, word_signed (by omega), show BitVec.toInt (0 : Word) = 0 from rfl]
    omega
  by_cases more : room < len + 1
  · rw [ite_eq_left (order.mpr more)]
    refine from_pc (a := here + 72#64) rfl ?_
    rv_step text run [r10]
    head_put code b text 32 o
    rv_step text run [r11]
    refine b.put code 40 1 (x := v &&& 0xff) (of_decide_eq_true rfl) (by decide)
      (fun q => read_low _ _ q) fun _ b text => ?_
    rv_step text run []
    exact ⟨_, .refl, .inr ⟨more, b.forget (fun _ m => m) fun _ mem => .tail _ mem,
      ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩, r10, rfl⟩⟩
  rw [ite_eq_right (mt order.mp more)]
  refine from_pc (a := here + 56#64) rfl ?_
  have total : word len + 1 = word (len + 1) := (BitVec.ofNat_add ..).symm
  rv_step text run [total]
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  refine from_pc (a := here + 64#64) rfl ?_
  rv_step text run [r10]
  have b := b.forget (l' := [(0, 8, link)]) (F := [(0, 8, ptr), (16, 8, word room), (24, 8, 0)])
    (fun _ m => m) (by simp [header])
  head_fill code b text 8 (word (len + 1))
  rv_step text run []
  exact ⟨_, .refl, .inl ⟨by omega, ⟨by dsimp only; decide, rfl, run.thread⟩,
    b.forget (fun _ m => m) (by simp [header]), r10, r11, rfl⟩⟩

/-- The method loads its arguments after the call of grow. -/
theorem grown (b : On [(40, 1, v &&& 0xff), (32, 8, o), (0, 8, link)]
      (header ptr (len + 1) room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferWriteByte)) (run : Runs (here + 84) sp g s)
    (r10 : s.regs 10 = word len) :
    CheckedArrives p s fun u => u.mem = s.mem ∧ Runs (here + 92) sp g u ∧ u.regs 10 = o ∧
      u.regs 11 = v &&& 0xff ∧ u.regs 5 = word len := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text 92 run [known% b 40 1 (v &&& 0xff), known% b 32 8 o, r10]
  exact ⟨b.stage.kept.get 40 1 (by decide) rfl (by decide) (by decide),
    b.stage.kept.load 32 (by decide) rfl, _, .refl, rfl, ⟨rfl, run.stack, run.thread⟩, rfl, rfl,
    rfl⟩

/-- The method stores the byte and returns no error. -/
theorem ends (b : On [(0, 8, link)] (header ptr (len + 1) room) s.mem)
    (code : Linked p I start (here, btcdRV64BufferWriteByte)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 92) sp g s) (r10 : s.regs 10 = o) (r11 : s.regs 11 = v)
    (r5 : s.regs 5 = word len) (fits : len + 1 ≤ room) (small : room < 2 ^ 62)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I ptr room s.mem) (mem : (ptr, room) ∈ rs)
    (apart : DisjointRead ptr room o 40) :
    CheckedArrives p s fun u => Runs link (sp + word 24) g u ∧
      Handles p H layout rs sp g depth I start first [(0, 8, link)] cost o 40
        (header ptr (len + 1) room) u.mem ∧
      u.mem = storeLE 1 s.mem (ptr + word len) v ∧ u.regs 10 = 0 := by
  have ex := code.1
  have text := code.now b.stage.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r10, r5, part% b 8 8 (word (len + 1))]
  refine ⟨b.get 8 8 (by decide) rfl (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  refine from_pc (a := here + 100#64) rfl ?_
  rv_step text run [r10, r5, r11, b.front (x := ptr) (k := 8) (.head _)]
  refine ⟨b.top 8 (by decide) (by decide), ?_⟩
  refine b.stage.store code own mem len 1 (BitVec.add_comm _ _) fits (Nat.mod_one _)
    fun q eq stage e text => ?_
  have b2 : Handles p H layout rs sp g depth I start first [(0, 8, link)] cost o 40
      (header ptr (len + 1) room) q :=
    { stage := stage
      own := b.own.after e.grown
      mine := b.mine
      lined := b.lined
      holds := fun q one => (e.read (b.own.safe.field q.1 q.2.1 (b.inside q one))
        (.single (apart.field _ _ (b.inside q one)))).trans (b.holds q one)
      inside := b.inside }
  have ⟨saved, access⟩ := b2.stage.kept.saved (link := link) (.head _)
  rv_step text run [saved, even]
  exact ⟨access, ⟨rfl, rfl, run.thread⟩, b2, by rw [eq, BitVec.add_comm], trivial⟩

end BtcLean.Impl.ISA.RV64.BufferWriteByte
