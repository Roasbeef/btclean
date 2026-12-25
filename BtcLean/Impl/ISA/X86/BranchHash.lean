import BtcLean.Impl.ISA.X86.LeafHash
import BtcLean.Impl.ISA.X86.TreeSteps

/-!
  # The blocks of btcd's branch hash on x86-64

  tapBranchHash compares two nodes, puts the smaller one first in a new slice
  and passes the slice to TaggedHash. The nodes of the commitment check have
  32 bytes each. The slice then has room for both, so the function never grows
  it.

  Checked claims:
  * Each block between two calls sets the argument registers of the next call.
  * The last block returns the hash in the result area.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The parts of the stack that the function may change. -/
def branchArea : List (Nat × Nat) := [(0, 216), (216, 80)]

/-- The linked address of the function. -/
abbrev branch : Word := btcdAMD64TapBranchHashBase

/-- The words that the function saves at its entry. -/
abbrev branchFields (link a b : Word) : Fields :=
  [(272, 8, b), (280, 8, 32), (248, 8, a), (256, 8, 32), (208, 8, link)]

/-- The words of the function after the comparison. The node at `a` comes
first. -/
abbrev sortedFields (link a b : Word) : Fields :=
  [(96, 8, 64), (160, 8, a), (168, 8, b), (104, 8, 32), (112, 8, 32), (208, 8, link)]

/-- The words of the function with the new slice at `o`. It holds `n` bytes. -/
abbrev pairFields (link b o n : Word) : Fields :=
  [(80, 8, n), (152, 8, o), (88, 8, 64), (168, 8, b), (104, 8, 32), (208, 8, link)]

/-- The words of the function with the message for TaggedHash. -/
abbrev messageFields (link o : Word) : Fields :=
  [(176, 8, o), (192, 8, 64), (184, 8, 64), (208, 8, link)]

/-- The state of the function in its frame. -/
abbrev InBranch := ReadyIn 296 branchArea

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link a b o d : Word}
  {D depth e fee cost most : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The prologue saves the arguments, and the function compares the nodes. -/
theorem branchEnter (user : Canonical p) (code : Linked p I start (branch, btcdAMD64TapBranchHash))
    (h : GoLocals writerAssert p H ⟨S, D, 80⟩ g I start start [(0, 80)] [] 0 s.mem)
    (deep : 224 ≤ D) (call : Calls branch link S g s) (a0 : s.regs 0 = a) (a1 : s.regs 3 = 32)
    (b0 : s.regs 7 = b) (b1 : s.regs 6 = 32) :
    CheckedArrives p s fun u =>
      InBranch p H (S - word 216) g (D - 216) I start start
        (Calls btcdAMD64BytesCompareBase (branch + 80) (S - word 216) g) (branchFields link a b) 0
        u ∧ u.regs 0 = a ∧ u.regs 3 = 32 ∧ u.regs 1 = s.regs 1 ∧ u.regs 7 = b ∧ u.regs 6 = 32 ∧
        u.regs 8 = s.regs 8 := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -80).toNat = S.toNat - 88 := by
    rw [show S - 8 + -80 = S - word 88 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 216 + word 200 := by simp only [word]; bv_decide
  have base : S - word 216 + word 200 - 200 = S - word 216 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 216, D - 216, 296⟩ g I start start branchArea
      [(208, 8, link)] 0 s.mem := opened call h 216 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 200 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(208, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base, a1]
  refine put user seat code 256 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, a0]
  refine put user seat code 248 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, b1]
  refine put user seat code 280 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd, b0]
  refine put user seat code 272 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero]
  refine putPair user seat code 216 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 232 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m7 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    .asked seat (by omega) (enters% run) (by decide), a0, a1, rfl, b0, b1, rfl⟩

/-- Choose one side of the conditional moves after a comparison. -/
local macro "choose_side " larger:ident run:ident : tactic =>
  `(tactic|
    simp (config := { decide := true }) only [zeroAdd, $larger:ident, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, true_and, put_apply, ($run).stack, BitVec.add_assoc])

/-- The function puts the smaller node first and asks for a slice with room for
both nodes. -/
theorem branchSort (user : Canonical p) (code : Linked p I start (branch, btcdAMD64TapBranchHash))
    (h : InBranch p H sp g depth I start first (Runs (branch + 80) sp g) (branchFields link a b)
      cost s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first (Calls btcdAMD64MakeSliceBase (branch + 213) sp g)
        (sortedFields link (if 0 < (s.regs 0).toInt then b else a)
          (if 0 < (s.regs 0).toInt then a else b)) cost u ∧
        u.regs 0 = btcdAMD64ByteTypeBase ∧ u.regs 3 = 0 ∧ u.regs 1 = word 64 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 248) 8 = a := h.know (248, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 256) 8 = 32 := h.know (256, 8, _) (by simp)
  have b0 : readLE s.mem (sp + 272) 8 = b := h.know (272, 8, _) (by simp)
  have b1 : readLE s.mem (sp + 280) 8 = 32 := h.know (280, 8, _) (by simp)
  x86_block text
  by_cases larger : 0 < (s.regs 0).toInt <;>
  · simp only [zeroAdd, run.stack, a1, b1]
    choose_side larger run
    refine ⟨h.get user (by decide), h.get user (by decide), put user h.locals code 112 8
      (of_decide_eq_true rfl) (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
    x86_block text
    choose_side larger run
    refine put user seat code 104 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
    have a2 : readLE m1 (sp + 248) 8 = a := seat.holds (248, 8, _) (by field_mem)
    have b2 : readLE m1 (sp + 272) 8 = b := seat.holds (272, 8, _) (by field_mem)
    x86_block text
    simp only [zeroAdd, run.stack, a2, b2]
    choose_side larger run
    refine ⟨h.get user (by decide), h.get user (by decide), put user seat code 168 8
      (of_decide_eq_true rfl) (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
    x86_block text
    choose_side larger run
    refine put user seat code 160 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
    x86_block text
    x86_block text
    simp only [zeroAdd, run.stack]
    refine put user seat code 96 8 (of_decide_eq_true rfl) (by decide)
      (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
    x86_block text
    simp only [run.stack]
    exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
      .asked (seat.forget (by simp)) deep (enters% run) (by decide),
      by change _ + _ = _; decide, rfl, rfl⟩

/-- The function moves the first node to the slice. -/
theorem branchFirst (user : Canonical p) (code : Linked p I start (branch, btcdAMD64TapBranchHash))
    (h : InBranch p H sp g depth I start first (Runs (branch + 213) sp g) (sortedFields link a b)
      cost s) (deep : 8 ≤ depth) (arg : s.regs 0 = o) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first (Calls btcdAMD64MemmoveBase (branch + 311) sp g)
        (pairFields link b o 32) cost u ∧ u.regs 0 = o ∧ u.regs 3 = a ∧ u.regs 1 = word 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 96) 8 = 64 := h.know (96, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 104) 8 = 32 := h.know (104, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 112) 8 = 32 := h.know (112, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 168) 8 = b := h.know (168, 8, _) (by simp)
  have a4 : readLE s.mem (sp + 160) 8 = a := h.know (160, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2, a3, a4]
  refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), h.get user (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  x86_block text
  simp only [zeroAdd, run.stack]
  have seat := h.locals.forget (l' := [(104, 8, 32), (168, 8, b), (208, 8, link)]) (by simp)
  refine put user seat code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack, arg]
  refine put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp)) deep (enters% run) (by decide), arg, rfl, rfl⟩

/-- The function moves the second node to the slice. -/
theorem branchSecond (user : Canonical p)
    (code : Linked p I start (branch, btcdAMD64TapBranchHash))
    (h : InBranch p H sp g depth I start first (Runs (branch + 311) sp g) (pairFields link b o 32)
      cost s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first (Calls btcdAMD64MemmoveBase (branch + 412) sp g)
        (pairFields link b o 64) cost u ∧ u.regs 0 = o + word 32 ∧ u.regs 3 = b ∧
        u.regs 1 = word 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 80) 8 = 32 := h.know (80, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 104) 8 = 32 := h.know (104, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 88) 8 = 64 := h.know (88, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 152) 8 = o := h.know (152, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2]
  refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, a3]
  refine ⟨h.get user (by decide), ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  have seat := h.locals.forget (l' := [(104, 8, 32), (168, 8, b), (208, 8, link)]) (by simp)
  refine put user seat code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 152 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have last : readLE m2 (sp + 168) 8 = b := seat.holds (168, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, last]
  exact ⟨h.get user (by decide), below user seat.frame deep, by dsimp only; decide, _,
    .refl, .asked (seat.forget (by simp)) deep (enters% run) (by decide), rfl, rfl, rfl⟩

/-- The function passes the slice to TaggedHash. -/
theorem branchMessage (user : Canonical p)
    (code : Linked p I start (branch, btcdAMD64TapBranchHash))
    (tag : Constant p I start (btcdAMD64TapBranchTagBase, btcdAMD64TapBranchTag))
    (h : InBranch p H sp g depth I start first (Runs (branch + 412) sp g) (pairFields link b o 64)
      cost s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InBranch p H sp g depth I start first (Calls btcdAMD64TaggedHashBase (branch + 496) sp g)
        (messageFields link o) cost u ∧ u.regs 0 = btcdAMD64TapBranchTextBase ∧
        (u.regs 3 = 9 ∧ u.regs 1 = 9) ∧ u.regs 7 = sp + word 176 ∧ u.regs 6 = 1 ∧
        u.regs 8 = 1 := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have a1 : readLE s.mem (sp + 80) 8 = 64 := h.know (80, 8, _) (by simp)
  obtain ⟨⟨g0, g1, g2⟩, w0, w1, w2⟩ := tag_words user .branch tag frame
  dsimp only [TapTag.x86] at g0 g1 g2 w0 w1 w2
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  rw [show branch + (412#64 + (7#64 + 8373149)) = btcdAMD64TapBranchTagBase by decide,
    show branch + (412#64 + (7#64 + (7#64 + 8373150))) = btcdAMD64TapBranchTagBase + 8 by decide,
    show branch + (412#64 + (7#64 + (7#64 + (7#64 + 8373151)))) = btcdAMD64TapBranchTagBase + 16 by
      decide, w0, w1, w2]
  refine ⟨g0, g1, g2, h.get user (by decide), put user h.locals code 184 8 (of_decide_eq_true rfl)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  have a2 : readLE m0 (sp + 88) 8 = 64 := seat.holds (88, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a2]
  refine ⟨h.get user (by decide), put user seat code 192 8 (of_decide_eq_true rfl)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  have a3 : readLE m1 (sp + 152) 8 = o := seat.holds (152, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a3]
  refine ⟨h.get user (by decide), put user seat code 176 8 (of_decide_eq_true rfl)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp)) deep (enters% run) (by decide), rfl, ⟨rfl, rfl⟩, rfl, rfl,
    rfl⟩

/-- The function copies the hash to its frame and to the result area, and
returns. -/
theorem branchReturn (user : Canonical p)
    (code : Linked p I start (branch, btcdAMD64TapBranchHash))
    (h : InBranch p H sp g depth I start first (Runs (branch + 496) sp g) l cost s)
    (at_ : (208, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47)
    (own : GoOwned p H ⟨sp, depth, 296⟩ I (s.regs 0) 32 s.mem) :
    CheckedArrives p s fun u => Runs link (sp + word 216) g u ∧
      ShaReply.argument u.mem (sp + word 216) 32 = ShaReply.argument s.mem (s.regs 0) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 296⟩ g I start first branchArea [] cost u.mem := by
  return_hash s sp user code h own canonical at_ 48 216 208 296

end BtcLean.Impl.ISA.X86.Taproot
