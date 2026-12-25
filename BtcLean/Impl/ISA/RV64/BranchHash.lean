import BtcLean.Impl.ISA.RV64.JoinWindow
import BtcLean.Impl.ISA.RV64.LeafHashRun
import BtcLean.Impl.ISA.RV64.TreeSteps

/-!
  # The blocks of btcd's branch hash on RV64

  tapBranchHash compares two nodes, puts the smaller one first in a new slice
  and passes the slice to TaggedHash. The nodes of the commitment check have
  32 bytes each. The slice then has room for both, so the function never grows
  it.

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
def branchArea : List (Nat × Nat) := [(0, 208), (216, 80)]

/-- The linked address of the function. -/
abbrev branch : Word := btcdRV64TapBranchHashBase

/-- The words that the function saves at its entry. -/
abbrev branchFields (link a b : Word) : Fields :=
  [(272, 8, b), (280, 8, 32), (248, 8, a), (256, 8, 32), (0, 8, link)]

/-- The words of the function after the comparison. The node at `a` comes
first. -/
abbrev sortedFields (link a b : Word) : Fields :=
  [(104, 8, 64), (168, 8, a), (112, 8, 32), (176, 8, b), (120, 8, 32), (0, 8, link)]

/-- The words of the function with the new slice at `o`. It holds `n` bytes. -/
abbrev pairFields (link b o n : Word) : Fields :=
  [(96, 8, 64), (112, 8, 32), (176, 8, b), (160, 8, o), (88, 8, n), (0, 8, link)]

/-- The words of the function with the message for TaggedHash. -/
abbrev messageFields (link o : Word) : Fields :=
  [(184, 8, o), (200, 8, 64), (192, 8, 64), (0, 8, link)]

/-- The state of the function in its frame. -/
abbrev InBranch := ReadyIn 296 branchArea

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link a b o d : Word}
  {D depth e fee cost most : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The prologue saves the arguments. -/
theorem branchEnter (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : GoLocals writerAssert p H ⟨S, D, 88⟩ g I start start [(8, 80)] [] 0 s.mem)
    (deep : 208 ≤ D) (pc : s.pc = branch) (stack : s.regs 2 = S) (thread : s.regs 27 = g)
    (ret : s.regs 1 = link) (a0 : s.regs 10 = a) (a1 : s.regs 11 = 32) (b0 : s.regs 13 = b)
    (b1 : s.regs 14 = 32) :
    CheckedArrives p s fun u =>
      InBranch p H (S - word 208) g (D - 208) I start start (branch + 68) (branchFields link a b) 0
        u ∧ u.regs 5 = S - word 208 + word 216 ∧ u.regs 6 = S - word 208 + word 216 + 32 ∧
        ∀ k, 10 ≤ k → k ≤ 15 → u.regs k = s.regs k := by
  refine from_pc pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have seat : GoLocals writerAssert p H ⟨S - word 208, D - 208, 296⟩ g I start start branchArea []
      0 s.mem := h.deeper (k := 208) deep rfl
  have base : S + -208 = S - word 208 := (BitVec.sub_eq_add_neg _ _).symm
  rv_window text ex
  simp only [stack, thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨⟨guard.1, guard.2.1⟩, ?_⟩
  have below : (S + -80).toNat = S.toNat - 80 := by
    rw [show S + -80 = S - word 80 from (BitVec.sub_eq_add_neg _ _).symm]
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
  refine put seat code 256 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [a0]
  refine put seat code 248 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [b1]
  refine put seat code 280 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  simp only [b0]
  refine put seat code 272 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_until text ex 68
  refine ⟨_, .refl, ⟨rfl, rfl, thread, seat⟩, rfl, rfl, fun k low high => ?_⟩
  interval_cases k <;> rfl

/-- The function compares the nodes. -/
theorem branchCompare (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : InBranch p H sp g depth I start first (branch + 68 + 38) l cost s) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first btcdRV64BytesCompareTrampolineBase l cost u ∧
        u.regs 1 = branch + 110 ∧ u.mem = s.mem ∧
        ∀ k, 10 ≤ k → k ≤ 15 → u.regs k = s.regs k := by
  refine from_pc (h.pc.trans (by decide : branch + 68 + 38 = branch + 106)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  refine ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl,
    by change _ + _ = _; decide, rfl, fun k low high => ?_⟩
  interval_cases k <;> rfl

/-- The function puts the smaller node first. -/
theorem branchSort (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : InBranch p H sp g depth I start first (branch + 110) (branchFields link a b) cost s) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first (branch + 134) [(0, 8, link)] cost u ∧
        u.regs 5 = 32 ∧ u.regs 6 = 32 ∧
        u.regs 7 = (if 0 < (s.regs 10).toInt then a else b) ∧
        u.regs 8 = (if 0 < (s.regs 10).toInt then b else a) := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 248) 8 = a := h.know (248, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 256) 8 = 32 := h.know (256, 8, _) (by simp)
  have b0 : readLE s.mem (sp + 272) 8 = b := h.know (272, 8, _) (by simp)
  have b1 : readLE s.mem (sp + 280) 8 = 32 := h.know (280, 8, _) (by simp)
  have rest := h.forget (l' := [(0, 8, link)]) (by simp)
  have zero : BitVec.toInt (0 : Word) = 0 := by decide
  rv_window text ex
  rw [zero]
  by_cases larger : 0 < (s.regs 10).toInt
  · rw [ite_eq_right (by simpa using larger)]
    simp only [larger, ite_true]
    rv_window text ex
    simp only [h.stack, a0, a1, b0, b1]
    exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
      rest.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_left (by simpa using larger)]
  simp only [larger, ite_false]
  rv_until text ex 134
  simp only [h.stack, a0, a1, b0, b1]
  exact ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide), _, .refl,
    rest.goto ⟨rfl, h.stack, h.thread⟩ rfl, rfl, rfl, rfl, rfl⟩

/-- The function asks for a slice with room for both nodes. -/
theorem branchSlice (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : InBranch p H sp g depth I start first (branch + 134) [(0, 8, link)] cost s)
    (sizes : s.regs 5 = 32 ∧ s.regs 6 = 32) (second : s.regs 7 = b) (one : s.regs 8 = a) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first btcdRV64MakeSliceTrampolineBase (sortedFields link a b)
        cost u ∧ u.regs 1 = branch + 194 ∧ u.regs 10 = btcdRV64ByteTypeBase ∧ u.regs 11 = 0 ∧
        u.regs 12 = word 64 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack, sizes]
  refine put h.locals code 120 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, second]
  refine put seat code 176 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack, sizes]
  refine put seat code 112 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [h.stack, one]
  refine put seat code 168 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [sizes]
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [h.stack]
  refine put seat code 104 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide,
    by change _ + _ = _; decide, rfl, rfl⟩

/-- The function moves the first node to the slice. -/
theorem branchFirst (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : InBranch p H sp g depth I start first (branch + 194) (sortedFields link a b) cost s)
    (arg : s.regs 10 = o) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first btcdRV64MemmoveTrampolineBase (pairFields link b o 32)
        cost u ∧ u.regs 1 = branch + 250 ∧ u.regs 10 = o ∧ u.regs 11 = a ∧
        u.regs 12 = word 32 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 120) 8 = 32 := h.know (120, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 112) 8 = 32 := h.know (112, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 176) 8 = b := h.know (176, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 168) 8 = a := h.know (168, 8, _) (by simp)
  have a4 : readLE s.mem (sp + 104) 8 = 64 := h.know (104, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0, a1, a2, a3, a4]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), h.get (by decide),
    h.get (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  rv_window text ex
  simp only [h.stack]
  refine put (h.locals.forget (l' := [(112, 8, 32), (176, 8, b), (0, 8, link)]) (by simp)) code 96 8
    (of_decide_eq_true rfl) (by decide) (by decide) (fun _ => Scan.read_eight _ _ _)
    fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack, arg]
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp)⟩,
    by change _ + _ = _; decide, arg, rfl, rfl⟩

/-- The function moves the second node to the slice. -/
theorem branchSecond (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : InBranch p H sp g depth I start first (branch + 250) (pairFields link b o 32) cost s) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first btcdRV64MemmoveTrampolineBase (pairFields link b o 64)
        cost u ∧ u.regs 1 = branch + 308 ∧ u.regs 10 = o + word 32 ∧ u.regs 11 = b ∧
        u.regs 12 = word 32 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 112) 8 = 32 := h.know (112, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 88) 8 = 32 := h.know (88, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 96) 8 = 64 := h.know (96, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 160) 8 = o := h.know (160, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a0, a1, a2]
  refine ⟨h.get (by decide), h.get (by decide), h.get (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window text ex
  simp only [h.stack, a3]
  refine ⟨h.get (by decide), ?_⟩
  rv_window text ex
  simp only [h.stack]
  refine put (h.locals.forget (l' := [(176, 8, b), (112, 8, 32), (0, 8, link)]) (by simp)) code 96 8
    (of_decide_eq_true rfl) (by decide) (by decide) (fun _ => Scan.read_eight _ _ _)
    fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 88 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 160 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have last : readLE m2 (sp + 176) 8 = b := seat.holds (176, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, last]
  exact ⟨seat.frame.get (by decide : Slot 296 (word 176) 8), _, .refl,
    ⟨by dsimp only; decide, h.stack, h.thread,
    seat.forget (by simp)⟩, by change _ + _ = _; decide, rfl, rfl, rfl⟩

/-- The function passes the slice to TaggedHash. -/
theorem branchMessage (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (tag : Constant p I start (btcdRV64TapBranchTagBase, btcdRV64TapBranchTag))
    (h : InBranch p H sp g depth I start first (branch + 308) (pairFields link b o 64) cost s) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first btcdRV64TaggedHashBase (messageFields link o) cost u ∧
        u.regs 1 = branch + 354 ∧ u.regs 10 = btcdRV64TapBranchTextBase ∧
        (u.regs 11 = 9 ∧ u.regs 12 = 9) ∧ u.regs 13 = sp + word 184 ∧ u.regs 14 = 1 ∧
        u.regs 15 = 1 := by
  refine from_pc h.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have a1 : readLE s.mem (sp + 88) 8 = 64 := h.know (88, 8, _) (by simp)
  obtain ⟨⟨g0, g1, g2⟩, w0, w1, w2⟩ := tag_words .branch tag frame
  dsimp only [TapTag.rv64] at g0 g1 g2 w0 w1 w2
  rv_window text ex
  rw [show branch + 7903240#64 = btcdRV64TapBranchTagBase by decide,
    show branch + 7903248#64 = btcdRV64TapBranchTagBase + 8 by decide,
    show branch + 7903256#64 = btcdRV64TapBranchTagBase + 16 by decide, w0, w1, w2]
  simp only [h.stack, a1]
  refine ⟨g0, g1, g2, h.get (by decide), put h.locals code 192 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  have a2 : readLE m0 (sp + 96) 8 = 64 := seat.holds (96, 8, _) (by simp)
  have more {q : Word} (slot : Slot 296 q 8) : DataAccess p.readable (sp + q) 8 :=
    seat.frame.get slot
  rv_window text ex
  simp only [h.stack, a2]
  refine ⟨more (by decide), put seat code 200 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  have a3 : readLE m1 (sp + 160) 8 = o := seat.holds (160, 8, _) (by simp)
  rv_window text ex
  simp only [h.stack, a3]
  refine ⟨more (by decide), put seat code 184 8 (of_decide_eq_true rfl)
    (by decide) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat.forget (by simp)⟩,
    by change _ + _ = _; decide, rfl, ⟨rfl, rfl⟩, congrArg (· + 184) h.stack, rfl, rfl⟩

/-- The function copies the hash to its frame. -/
theorem branchReply (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : InBranch p H sp g depth I start first (branch + 354) l cost s) (arg : s.regs 10 = d) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first (branch + 362) l cost u ∧ u.regs 10 = d ∧
        u.regs 7 = sp + word 56 ∧ u.regs 6 = d + 32 ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 362
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, arg, congrArg (· + 56) h.stack,
    congrArg (· + 32) arg, rfl⟩

/-- The function copies the hash to the result area. -/
theorem branchResult (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : InBranch p H sp g depth I start first (branch + 362 + 72) l cost s) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first (branch + 444) l cost u ∧ u.regs 8 = sp + word 56 ∧
        u.regs 7 = sp + word 216 ∧ u.regs 6 = sp + word 56 + 32 ∧ u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : branch + 362 + 72 = branch + 434)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_until text ex 444
  exact ⟨_, .refl, h.goto ⟨rfl, h.stack, h.thread⟩ rfl, congrArg (· + 56) h.stack,
    congrArg (· + 216) h.stack, congrArg (· + 88) h.stack, rfl⟩

/-- The function returns. -/
theorem branchLeave (code : Linked p I start (branch, btcdRV64TapBranchHash))
    (h : InBranch p H sp g depth I start first (branch + 444 + 72) l cost s)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => u.pc = link ∧ u.regs 2 = sp + 208 ∧ u.regs 27 = g ∧
      u.mem = s.mem := by
  refine from_pc (h.pc.trans (by decide : branch + 444 + 72 = branch + 516)) ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, even, trivial, h.thread, trivial⟩

end BtcLean.Impl.ISA.RV64.Taproot
