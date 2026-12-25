import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.TreeSteps

/-!
  # The blocks of btcd's Taproot output key on RV64

  TaprootOutputKey parses the internal key, hashes it with the root and calls
  the curve arithmetic. The Go compiler moves each array between two calls by
  way of a spare part of the frame, so the function contains four copy loops.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
  * After a parse error the function returns the error.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def keyArea : List (Nat × Nat) := [(0, 128), (136, 80)]

/-- The linked address of the function. -/
abbrev outKey : Word := btcdRV64TaprootOutputKeyBase

/-- The words that the function saves: its link and the arguments. -/
abbrev keyFields (link : Word) (r : Nat → Word) : Fields :=
  [(176, 8, r 11), (168, 8, r 10), (184, 8, r 12), (192, 8, r 13), (200, 8, r 14), (208, 8, r 15),
    (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InKey := ReadyIn 216 keyArea

variable {p : Permissions} {H : GoHeap} {S sp g link : Word} {D depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {r : Nat → Word}

/-- The prologue saves the arguments. -/
theorem keyEnter (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : GoLocals writerAssert p H ⟨S, D, 88⟩ g I start start [(8, 80)] [] 0 s.mem)
    (deep : 128 ≤ D) (pc : s.pc = outKey) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) :
    CheckedArrives p s fun u =>
      InKey p H (S - word 128) g (D - 128) I start start (outKey + 68) (keyFields link s.regs) 0
        u ∧ u.regs 5 = S - word 128 + word 136 ∧ u.regs 6 = S - word 128 + word 136 + 32 ∧
        ∀ k, 10 ≤ k → k ≤ 15 → u.regs k = s.regs k := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 128, D - 128, 216⟩ g I start start keyArea []
      0 s.mem := h.deeper (k := 128) deep rfl
  have base : S + -128 = S - word 128 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  rw [ite_eq_left (by rw [decide_eq_true_iff]; omega)]
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut seat code (List.forall_mem_nil _) (by decide) (by decide) fun m0 seat text => ?_
  rv_window text ex
  simp only [stack, ret, base]
  refine linkPut (seat.forget (List.forall_mem_nil _)) code (List.forall_mem_nil _) (by decide)
    (by decide) fun m1 seat text => ?_
  rv_window text ex
  refine put seat code 208 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  refine put seat code 200 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  refine put seat code 192 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  refine put seat code 184 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_window text ex
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  rv_window text ex
  refine put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  rv_until text ex 68
  refine ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl, fun k low high => ?_⟩
  interval_cases k <;> rfl

/-- The function parses the internal key. -/
theorem keyParse (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 68 + 38) l cost s) :
    CheckedArrives p s fun u =>
      InKey p H sp g depth I start first btcdRV64SchnorrParsePubKeyBase l cost u ∧
        u.regs 1 = outKey + 110 ∧ u.mem = s.mem ∧ ∀ k, 10 ≤ k → k ≤ 15 → u.regs k = s.regs k := by
  refine from_pc (h.pc.trans (by decide : outKey + 68 + 38 = outKey + 106)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  refine ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, rfl, fun k low high => ?_⟩
  interval_cases k <;> rfl

/-- The function returns the error of the parser. -/
theorem keyFail (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 110) l cost s) (error : s.regs 11 ≠ 0)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 128 ∧ u.regs 27 = g ∧
      u.regs 11 = s.regs 11 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  rw [ite_eq_right (by simpa using error)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

/-- The function hashes the key and the root. -/
theorem keyHash (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 110) (keyFields link r) cost s)
    (none : s.regs 11 = 0) :
    CheckedArrives p s fun u =>
      InKey p H sp g depth I start first btcdRV64TapTweakHashBase (keyFields link r) cost u ∧
        u.regs 1 = outKey + 140 ∧ u.mem = s.mem ∧ ∀ k, 10 ≤ k → k ≤ 15 → u.regs k = r k := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 168) 8 = r 10 := h.know (168, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 176) 8 = r 11 := h.know (176, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 184) 8 = r 12 := h.know (184, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 192) 8 = r 13 := h.know (192, 8, _) (by simp)
  have a4 : readLE s.mem (sp + 200) 8 = r 14 := h.know (200, 8, _) (by simp)
  have a5 : readLE s.mem (sp + 208) 8 = r 15 := h.know (208, 8, _) (by simp)
  rv_window text ex
  rw [ite_eq_left (by simpa using none)]
  rv_window text ex
  simp only [h.stack, a0, a1, a2, a3, a4, a5]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide),
    h.get (by decide), h.get (by decide), _, .refl,
    h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, by change _ + _ = _; decide, rfl,
    fun k low high => ?_⟩
  interval_cases k <;> rfl

/-- The registers of a copy loop from register 8 to register 7 inside the
frame. All other registers stay. -/
def Copies (sp : Word) (i o : Nat) (s u : State) : Prop :=
  u.regs 8 = sp + word i ∧ u.regs 7 = sp + word o ∧ u.regs 6 = sp + word i + 32 ∧ u.mem = s.mem ∧
    ∀ k, 10 ≤ k → k ≤ 15 → u.regs k = s.regs k

/-- Run the three instructions before a copy loop. -/
local macro "key_copy " code:ident h:ident stop:num : tactic =>
  `(tactic|
    (have text := ($code).now ($h).locals.frame
     have ex := ($code).1
     dsimp only at text ex
     rv_until text ex $stop
     refine ⟨_, .refl, ($h).goto ⟨rfl, ($h).stack, ($h).thread⟩ rfl, congrArg (· + _) ($h).stack,
       congrArg (· + _) ($h).stack, ?_, rfl, fun k low high => ?_⟩
     · rw [BitVec.add_assoc]; exact congrArg (· + _) ($h).stack
     interval_cases k <;> rfl))

/-- The function copies the tweak hash away from the result area. -/
theorem keyTake (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 140) l cost s) :
    CheckedArrives p s fun u =>
      InKey p H sp g depth I start first (outKey + 150) l cost u ∧ Copies sp 8 96 s u := by
  refine from_pc h.pc ?_
  key_copy code h 150

/-- The function copies the tweak hash to the argument area. -/
theorem keyGive (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 150 + 72) l cost s) :
    CheckedArrives p s fun u =>
      InKey p H sp g depth I start first (outKey + 232) l cost u ∧ Copies sp 96 8 s u := by
  refine from_pc (h.pc.trans (by decide : outKey + 150 + 72 = outKey + 222)) ?_
  key_copy code h 232

/-- The function calls the curve arithmetic. -/
theorem keyCurve (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 232 + 72) l cost s)
    (sub : ∀ q ∈ keyFields link r, q ∈ l) :
    CheckedArrives p s fun u =>
      InKey p H sp g depth I start first btcdRV64TaprootOutputKeyFromTweakBase (keyFields link r)
        cost u ∧ u.regs 1 = outKey + 314 ∧ u.mem = s.mem ∧ u.regs 10 = r 10 ∧ u.regs 11 = r 11 ∧
        u.regs 12 = r 12 := by
  have h := h.forget sub
  refine from_pc (h.pc.trans (by decide : outKey + 232 + 72 = outKey + 304)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 168) 8 = r 10 := h.know (168, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 176) 8 = r 11 := h.know (176, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 184) 8 = r 12 := h.know (184, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0, a1, a2]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, by change _ + _ = _; decide, rfl, rfl,
    rfl, rfl⟩

/-- The function copies the output key away from the argument area. -/
theorem keyFetch (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 314) l cost s) :
    CheckedArrives p s fun u =>
      InKey p H sp g depth I start first (outKey + 324) l cost u ∧ Copies sp 40 96 s u := by
  refine from_pc h.pc ?_
  key_copy code h 324

/-- The function copies the output key to the result area. -/
theorem keyResult (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 324 + 72) l cost s) :
    CheckedArrives p s fun u =>
      InKey p H sp g depth I start first (outKey + 406) l cost u ∧ Copies sp 96 136 s u := by
  refine from_pc (h.pc.trans (by decide : outKey + 324 + 72 = outKey + 396)) ?_
  key_copy code h 406

/-- The function returns. -/
theorem keyLeave (code : Linked p I start (outKey, btcdRV64TaprootOutputKey))
    (h : InKey p H sp g depth I start first (outKey + 406 + 72) l cost s)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 128 ∧ u.regs 27 = g ∧
      u.regs 10 = s.regs 10 ∧ u.regs 11 = s.regs 11 ∧ u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : outKey + 406 + 72 = outKey + 478)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot
