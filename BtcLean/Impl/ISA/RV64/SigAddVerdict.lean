import BtcLean.Impl.ISA.RV64.SigAddBuild

/-!
  # The verdict of btcd's CHECKSIGADD opcode on RV64

  After the verify method the opcode pushes the number plus one, or it returns a
  script error for a wrong signature. For an empty signature it pushes the number
  itself. After the push the opcode returns without an error.

  Checked claims:
  * The opcode calls PushInt on the data stack with the number or its successor.
  * A wrong signature that is not empty is an error.
  * The return after the push restores the stack and gives the nil error.
-/

namespace BtcLean.Impl.ISA.RV64.SigAdd

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.OpTapscript (Operands)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link num : Word} {depth cost : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {q : Operands}

/-- The return address of the push for the answer `bit`. -/
def pushed (bit : Bool) : Word := if bit then sigAdd + 750 else sigAdd + 846

/-- The number that the opcode pushes for the answer `bit`. -/
def counted (num : Word) (bit : Bool) : Word := if bit then num + 1 else num

/-- The opcode calls PushInt with the count for the answer `bit`. -/
def Pushes (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (q : Operands) (link num : Word) (cost : Nat) (bit : Bool) (t : State) :
    Prop :=
  InAdd p H sp g depth I start first btcdRV64PushIntBase (kept q link num) cost t ∧
    t.regs 1 = pushed bit ∧ t.regs 10 = q.vm + 288 ∧ t.regs 11 = counted num bit

/-- The answer true leads to the push of the next number. -/
theorem accept (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 728) (kept q link num) cost s)
    (at_ : s.regs 10 &&& 0xff = 1) :
    CheckedArrives p s (Pushes p H sp g depth I start first q link num cost true) := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have count : readLE s.mem (sp + 384) 8 = num := h.locals.holds (384, 8, num) (by simp)
  have stack : readLE s.mem (sp + 696) 8 = q.vm + 288 :=
    h.locals.holds (696, 8, q.vm + 288) (by simp)
  rv_window text ex
  simp only [show s.regs 10 &&& 255 = 1 from at_]
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, count, stack]
  exact ⟨h.get (by decide), h.get (by decide), _, .refl,
    ⟨by change _ + _ = _; decide, h.stack, h.thread, h.locals⟩, by change _ + _ = _; decide, rfl,
    rfl⟩

/-- An empty signature leads to the push of the same number. -/
theorem skip (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 836) (kept q link num) cost s) :
    CheckedArrives p s (Pushes p H sp g depth I start first q link num cost false) := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have count : readLE s.mem (sp + 384) 8 = num := h.locals.holds (384, 8, num) (by simp)
  have stack : readLE s.mem (sp + 696) 8 = q.vm + 288 :=
    h.locals.holds (696, 8, q.vm + 288) (by simp)
  rv_window text ex
  simp only [h.stack, count, stack]
  exact ⟨h.get (by decide), h.get (by decide), _, .refl,
    ⟨by change _ + _ = _; decide, h.stack, h.thread, h.locals⟩, by change _ + _ = _; decide, rfl,
    rfl⟩

/-- A wrong signature that is not empty is an error, which the opcode builds in
its frame. -/
theorem refuse (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 728) (kept q link num) cost s)
    (at_ : s.regs 10 &&& 0xff = 0) :
    CheckedArrives p s (Raises 1064 addArea p H sp g depth I start first (kept q link num) cost
      992 (sigAdd + 806)) := by
  have seat := h.locals
  refine from_pc h.pc ?_
  have text := code.now seat.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [show s.regs 10 &&& 255 = 0 from at_]
  rw [ite_eq_left (by decide)]
  rv_error_step h seat text ex code 992
  rv_error_step h seat text ex code 1000
  rv_error_step h seat text ex code 1008
  rv_window text ex
  simp only [h.stack]
  exact ⟨_, .refl, ⟨by change _ + _ = _; decide, h.stack, h.thread, seat⟩,
    by change _ + _ = _; decide, by change _ + _ = _; decide, rfl⟩

/-- The error of a wrong signature leaves the opcode. -/
theorem leaveRefusal (code : Linked p I start addText)
    (h : InAdd p H sp g depth I start first (sigAdd + 806) (kept q link num) cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => Fails 1016 sp g link t ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, back⟩ := h.linkGet (link := link) (by simp) (by decide)
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, ⟨even, rfl, h.thread, by change (_ + _ : Word) ≠ 0; decide⟩, trivial⟩

/-- After the push the opcode returns the nil error. -/
theorem finish (code : Linked p I start addText) (bit : Bool)
    (h : InAdd p H sp g depth I start first (pushed bit) (kept q link num) cost s)
    (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun t => (t.pc = link ∧ t.regs 2 = sp + word 1016 ∧ t.regs 27 = g) ∧
      t.regs 10 = 0 ∧ t.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, back⟩ := h.linkGet (link := link) (by simp) (by decide)
  cases bit
  · change CheckedArrives p ⟨sigAdd + 846, _, _⟩ _
    rv_window text ex
    simp only [h.stack, back]
    exact ⟨get, ⟨even, rfl, h.thread⟩, trivial⟩
  change CheckedArrives p ⟨sigAdd + 750, _, _⟩ _
  rv_window text ex
  simp only [h.stack, back]
  exact ⟨get, ⟨even, rfl, h.thread⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.SigAdd
