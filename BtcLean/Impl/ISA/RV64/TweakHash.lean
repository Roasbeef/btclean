import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.TreeSteps

/-!
  # The blocks of btcd's tweak hash on RV64

  TapTweakHash puts the internal key and the root in a new slice and passes
  the slice to TaggedHash. In a commitment check both have 32 bytes. The slice
  then has room for both, so the function never grows it.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def tweakArea : List (Nat × Nat) := [(0, 176), (184, 80)]

/-- The linked address of the function. -/
abbrev tweak : Word := btcdRV64TapTweakHashBase

/-- The words that the function saves at its entry. -/
abbrev tweakFields (link a b : Word) : Fields :=
  [(240, 8, b), (248, 8, 32), (216, 8, a), (224, 8, 32), (0, 8, link)]

/-- The words of the function with the new slice at `o`. It holds `n` bytes. -/
abbrev tweakPair (link b o n : Word) : Fields :=
  [(96, 8, 64), (248, 8, 32), (240, 8, b), (144, 8, o), (88, 8, n), (0, 8, link)]

/-- The words of the function with the message for TaggedHash. -/
abbrev tweakMessageFields (link o : Word) : Fields :=
  [(152, 8, o), (168, 8, 64), (160, 8, 64), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InTweak := ReadyIn 264 tweakArea

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link a b o d : Word}
  {D depth e fee cost most : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The prologue saves the arguments. -/
theorem tweakEnter (code : Linked p I start (tweak, btcdRV64TapTweakHash))
    (h : GoLocals writerAssert p H ⟨S, D, 88⟩ g I start start [(8, 80)] [] 0 s.mem)
    (deep : 176 ≤ D) (pc : s.pc = tweak) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (a0 : s.regs 10 = a) (a1 : s.regs 11 = 32) (b0 : s.regs 13 = b)
    (b1 : s.regs 14 = 32) :
    CheckedArrives p s fun u =>
      InTweak p H (S - word 176) g (D - 176) I start start (tweak + 68) (tweakFields link a b) 0
        u ∧ u.regs 5 = S - word 176 + word 184 ∧ u.regs 6 = S - word 176 + word 184 + 32 ∧
        ∀ k, 10 ≤ k → k ≤ 15 → u.regs k = s.regs k := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 176, D - 176, 264⟩ g I start start tweakArea []
      0 s.mem := h.deeper (k := 176) deep rfl
  have base : S + -176 = S - word 176 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  have below : (S + -48).toNat = S.toNat - 48 := by
    rw [show S + -48 = S - word 48 from (BitVec.sub_eq_add_neg _ _).symm]
    exact StackArea.below_nat (by omega)
  rw [ite_eq_left (by rw [decide_eq_true_iff, below]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  simp only [a1]
  refine put seat code 224 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [a0]
  refine put seat code 216 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [b1]
  refine put seat code 248 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  simp only [b0]
  refine put seat code 240 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_until text ex 68
  refine ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl, fun k low high => ?_⟩
  interval_cases k <;> rfl

/-- The function asks for a slice with room for both. -/
theorem tweakSlice (code : Linked p I start (tweak, btcdRV64TapTweakHash))
    (h : InTweak p H sp g depth I start first (tweak + 68 + 38) (tweakFields link a b) cost s)
    (sizes : s.regs 11 = 32 ∧ s.regs 14 = 32) :
    CheckedArrives p s fun u =>
      InTweak p H sp g depth I start first btcdRV64MakeSliceTrampolineBase
        ((104, 8, 64) :: tweakFields link a b) cost u ∧ u.regs 1 = tweak + 162 ∧
        u.regs 10 = btcdRV64ByteTypeBase ∧ u.regs 11 = 0 ∧ u.regs 12 = word 64 := by
  refine from_pc (h.pc.trans (by decide : tweak + 68 + 38 = tweak + 106)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [sizes]
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [h.stack]
  refine put h.locals code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide, rfl, rfl⟩

/-- The function moves the key to the slice. -/
theorem tweakFirst (code : Linked p I start (tweak, btcdRV64TapTweakHash))
    (h : InTweak p H sp g depth I start first (tweak + 162)
      ((104, 8, 64) :: tweakFields link a b) cost s) (arg : s.regs 10 = o) :
    CheckedArrives p s fun u =>
      InTweak p H sp g depth I start first btcdRV64MemmoveTrampolineBase (tweakPair link b o 32)
        cost u ∧ u.regs 1 = tweak + 222 ∧ u.regs 10 = o ∧ u.regs 11 = a ∧
        u.regs 12 = word 32 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 224) 8 = 32 := h.know (224, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 104) 8 = 64 := h.know (104, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 240) 8 = b := h.know (240, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 248) 8 = 32 := h.know (248, 8, _) (by simp)
  have a4 : readLE s.mem (sp + 216) 8 = a := h.know (216, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, arg, a0, a1, a2, a3, a4]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide),
    h.get (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  rv_window text ex
  simp only [h.stack]
  refine put (h.locals.forget (l' := [(248, 8, 32), (240, 8, b), (0, 8, link)]) (by simp)) code 96 8
    (of_decide_eq_true rfl) (by decide) (by decide) (fun _ => Scan.read_eight _ _ _)
    fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 144 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp)⟩,
    by change _ + _ = _; decide, rfl, rfl, rfl⟩

/-- The function moves the root to the slice. -/
theorem tweakSecond (code : Linked p I start (tweak, btcdRV64TapTweakHash))
    (h : InTweak p H sp g depth I start first (tweak + 222) (tweakPair link b o 32) cost s) :
    CheckedArrives p s fun u =>
      InTweak p H sp g depth I start first btcdRV64MemmoveTrampolineBase (tweakPair link b o 64)
        cost u ∧ u.regs 1 = tweak + 280 ∧ u.regs 10 = o + word 32 ∧ u.regs 11 = b ∧
        u.regs 12 = word 32 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 248) 8 = 32 := h.know (248, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 88) 8 = 32 := h.know (88, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 96) 8 = 64 := h.know (96, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 144) 8 = o := h.know (144, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0, a1, a2]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, a3]
  refine ⟨h.get (by decide), ?_⟩
  rv_window text ex
  simp only [h.stack]
  refine put (h.locals.forget (l' := [(240, 8, b), (248, 8, 32), (0, 8, link)]) (by simp)) code 88 8
    (of_decide_eq_true rfl) (by decide) (by decide) (fun _ => Scan.read_eight _ _ _)
    fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 96 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 144 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have last : readLE m2 (sp + 240) 8 = b := seat.holds (240, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, last]
  exact ⟨seat.frame.get (by decide : Slot 264 (word 240) 8), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp)⟩,
    by change _ + _ = _; decide, rfl, rfl, rfl⟩

/-- The function passes the slice to TaggedHash. -/
theorem tweakMessage (code : Linked p I start (tweak, btcdRV64TapTweakHash))
    (tag : Constant p I start (btcdRV64TapTweakTagBase, btcdRV64TapTweakTag))
    (h : InTweak p H sp g depth I start first (tweak + 280) (tweakPair link b o 64) cost s) :
    CheckedArrives p s fun u =>
      InTweak p H sp g depth I start first btcdRV64TaggedHashBase (tweakMessageFields link o) cost u
      ∧
        u.regs 1 = tweak + 326 ∧ u.regs 10 = btcdRV64TapTweakTextBase ∧
        (u.regs 11 = 8 ∧ u.regs 12 = 8) ∧ u.regs 13 = sp + word 152 ∧ u.regs 14 = 1 ∧
        u.regs 15 = 1 := by
  refine from_pc h.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have a1 : readLE s.mem (sp + 88) 8 = 64 := h.know (88, 8, _) (by simp)
  obtain ⟨⟨g0, g1, g2⟩, w0, w1, w2⟩ := tag_words .tweak tag frame
  dsimp only [TapTag.rv64] at g0 g1 g2 w0 w1 w2
  rv_window text ex
  rw [show tweak + 8000792#64 = btcdRV64TapTweakTagBase by decide,
    show tweak + 8000800#64 = btcdRV64TapTweakTagBase + 8 by decide,
    show tweak + 8000808#64 = btcdRV64TapTweakTagBase + 16 by decide, w0, w1, w2]
  simp only [h.stack, a1]
  refine ⟨g0, g1, g2, h.get (by decide), put h.locals code 160 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  have a2 : readLE m0 (sp + 96) 8 = 64 := seat.holds (96, 8, _) (by simp)
  have more {q : Word} (slot : Slot 264 q 8) : DataAccess p.readable (sp + q) 8 :=
    seat.frame.get slot
  rv_window text ex
  simp only [h.stack, a2]
  refine ⟨more (by decide), put seat code 168 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  have a3 : readLE m1 (sp + 144) 8 = o := seat.holds (144, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a3]
  refine ⟨more (by decide), put seat code 152 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp)⟩,
    by change _ + _ = _; decide, rfl, ⟨rfl, rfl⟩, congrArg (· + 152) h.stack, rfl, rfl⟩

/-- The function copies the hash to its frame. -/
theorem tweakReply (code : Linked p I start (tweak, btcdRV64TapTweakHash))
    (h : InTweak p H sp g depth I start first (tweak + 326) l cost s) (arg : s.regs 10 = d) :
    CheckedArrives p s fun u =>
      InTweak p H sp g depth I start first (tweak + 334) l cost u ∧ u.regs 10 = d ∧
        u.regs 7 = sp + word 56 ∧ u.regs 6 = d + 32 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 334
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, arg, congrArg (· + 56) h.stack,
    congrArg (· + 32) arg, rfl⟩

/-- The function copies the hash to the result area. -/
theorem tweakResult (code : Linked p I start (tweak, btcdRV64TapTweakHash))
    (h : InTweak p H sp g depth I start first (tweak + 334 + 72) l cost s) :
    CheckedArrives p s fun u =>
      InTweak p H sp g depth I start first (tweak + 416) l cost u ∧ u.regs 8 = sp + word 56 ∧
        u.regs 7 = sp + word 184 ∧ u.regs 6 = sp + word 56 + 32 ∧ u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : tweak + 334 + 72 = tweak + 406)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 416
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, congrArg (· + 56) h.stack,
    congrArg (· + 184) h.stack, congrArg (· + 88) h.stack, rfl⟩

/-- The function returns. -/
theorem tweakLeave (code : Linked p I start (tweak, btcdRV64TapTweakHash))
    (h : InTweak p H sp g depth I start first (tweak + 416 + 72) l cost s)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 176 ∧ u.regs 27 = g ∧
      u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : tweak + 416 + 72 = tweak + 488)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot
