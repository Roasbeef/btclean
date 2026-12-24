import BtcLean.Impl.ISA.X86.LeafHash
import BtcLean.Impl.ISA.X86.TreeSteps

/-!
  # The blocks of btcd's tweak hash on x86-64

  TapTweakHash puts the internal key and the Merkle root in a new slice and
  passes it to TaggedHash. Both slices have 32 bytes in the commitment check.
  The slice then has room for both, so the function never grows it.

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
def tweakArea : List (Nat × Nat) := [(0, 184), (184, 80)]

/-- The linked address of the function. -/
abbrev tweak : Word := btcdAMD64TapTweakHashBase

/-- The words that the function saves before it asks for a slice. -/
abbrev tweakFields (link a b : Word) : Fields :=
  [(96, 8, 64), (240, 8, b), (248, 8, 32), (216, 8, a), (224, 8, 32), (176, 8, link)]

/-- The words of the function with the new slice at `o`. It holds `n` bytes. -/
abbrev tweakPair (link b o n : Word) : Fields :=
  [(80, 8, n), (136, 8, o), (88, 8, 64), (240, 8, b), (248, 8, 32), (176, 8, link)]

/-- The words of the function with the message for TaggedHash. -/
abbrev tweakMessageFields (link o : Word) : Fields :=
  [(144, 8, o), (160, 8, 64), (152, 8, 64), (176, 8, link)]

/-- The state of the function in its frame. -/
abbrev InTweak := ReadyIn 264 tweakArea

variable {p : Permissions} {lib : Library} {H : GoHeap} {S sp g link a b o : Word}
  {D depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The prologue saves the arguments, and the function asks for a slice with room for
both inputs. -/
theorem tweakEnter (user : Canonical p) (code : Linked p I start (tweak, btcdAMD64TapTweakHash))
    (h : GoLocals writerAssert p H ⟨S, D, 80⟩ g I start start [(0, 80)] [] 0 s.mem)
    (deep : 192 ≤ D) (call : Calls tweak link S g s) (a0 : s.regs 0 = a) (a1 : s.regs 3 = 32)
    (b0 : s.regs 7 = b) (b1 : s.regs 6 = 32) :
    CheckedArrives p s fun u =>
      InTweak p H (S - word 184) g (D - 184) I start start
        (Calls btcdAMD64MakeSliceBase (tweak + 125) (S - word 184) g) (tweakFields link a b) 0
        u ∧ u.regs 0 = btcdAMD64ByteTypeBase ∧ u.regs 3 = 0 ∧ u.regs 1 = word 64 := by
  have run := call.run
  refine from_pc run.pc ?_
  have frame := h.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  dsimp only at bound text ex
  have less : (S - 8 + -48).toNat = S.toNat - 56 := by
    rw [show S - 8 + -48 = S - word 56 by simp only [word]; bv_decide]
    exact StackArea.below_nat (by omega)
  have bp : S - 8 - 8 = S - word 184 + word 168 := by simp only [word]; bv_decide
  have base : S - word 184 + word 168 - 168 = S - word 184 := by simp only [word]; bv_decide
  have low : GoLocals writerAssert p H ⟨S - word 184, D - 184, 264⟩ g I start start tweakArea
      [(176, 8, link)] 0 s.mem := opened call h 184 (by omega) rfl
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine put user low code 168 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  have seat := seat.forget (l' := [(176, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base, a1]
  refine put user seat code 224 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, a0]
  refine put user seat code 216 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, b1]
  refine put user seat code 248 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd, b0]
  refine put user seat code 240 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd, addZero]
  refine putPair user seat code 184 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd]
  refine putPair user seat code 200 ⟨of_decide_eq_true rfl, of_decide_eq_true rfl⟩ (by decide)
    fun m7 seat text => ?_
  x86_block text
  simp only [a1, b1]
  rw [ite_eq_left (by decide)]
  x86_block text
  simp only [zeroAdd]
  refine put user seat code 96 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m8 seat text => ?_
  x86_block text
  exact ⟨below user seat.frame (by omega), by dsimp only; decide, _, .refl,
    .asked seat (by omega) (enters% run) (by decide), by change _ + _ = _; decide, rfl, rfl⟩

/-- The function moves the key to the slice. -/
theorem tweakFirst (user : Canonical p) (code : Linked p I start (tweak, btcdAMD64TapTweakHash))
    (h : InTweak p H sp g depth I start first (Runs (tweak + 125) sp g) (tweakFields link a b)
      cost s) (deep : 8 ≤ depth) (arg : s.regs 0 = o) :
    CheckedArrives p s fun u =>
      InTweak p H sp g depth I start first (Calls btcdAMD64MemmoveBase (tweak + 248) sp g)
        (tweakPair link b o 32) cost u ∧ u.regs 0 = o ∧ u.regs 3 = a ∧ u.regs 1 = word 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 96) 8 = 64 := h.know (96, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 224) 8 = 32 := h.know (224, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 248) 8 = 32 := h.know (248, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 240) 8 = b := h.know (240, 8, _) (by simp)
  have a4 : readLE s.mem (sp + 216) 8 = a := h.know (216, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, arg, a0, a1, a2, a3, a4]
  refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide),
    h.get user (by decide), h.get user (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  x86_block text
  simp only [zeroAdd, run.stack]
  have seat := h.locals.forget (l' := [(240, 8, b), (248, 8, 32), (176, 8, link)]) (by simp)
  refine put user seat code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 136 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp)) deep (enters% run) (by decide), rfl, rfl, rfl⟩

/-- The function moves the root to the slice. -/
theorem tweakSecond (user : Canonical p) (code : Linked p I start (tweak, btcdAMD64TapTweakHash))
    (h : InTweak p H sp g depth I start first (Runs (tweak + 248) sp g) (tweakPair link b o 32)
      cost s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InTweak p H sp g depth I start first (Calls btcdAMD64MemmoveBase (tweak + 357) sp g)
        (tweakPair link b o 64) cost u ∧ u.regs 0 = o + word 32 ∧ u.regs 3 = b ∧
        u.regs 1 = word 32 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have a0 : readLE s.mem (sp + 80) 8 = 32 := h.know (80, 8, _) (by simp)
  have a1 : readLE s.mem (sp + 248) 8 = 32 := h.know (248, 8, _) (by simp)
  have a2 : readLE s.mem (sp + 88) 8 = 64 := h.know (88, 8, _) (by simp)
  have a3 : readLE s.mem (sp + 136) 8 = o := h.know (136, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a0, a1, a2]
  refine ⟨h.get user (by decide), h.get user (by decide), h.get user (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, a3]
  refine ⟨h.get user (by decide), ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  have seat := h.locals.forget (l' := [(240, 8, b), (248, 8, 32), (176, 8, link)]) (by simp)
  refine put user seat code 80 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 88 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine put user seat code 136 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  have last : readLE m2 (sp + 240) 8 = b := seat.holds (240, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, last]
  exact ⟨h.get user (by decide), below user seat.frame deep, by dsimp only; decide, _,
    .refl, .asked (seat.forget (by simp)) deep (enters% run) (by decide), rfl, rfl, rfl⟩

/-- The function passes the slice to TaggedHash. -/
theorem tweakMessage (user : Canonical p)
    (code : Linked p I start (tweak, btcdAMD64TapTweakHash))
    (tag : Constant p I start (btcdAMD64TapTweakTagBase, btcdAMD64TapTweakTag))
    (h : InTweak p H sp g depth I start first (Runs (tweak + 357) sp g) (tweakPair link b o 64)
      cost s) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InTweak p H sp g depth I start first (Calls btcdAMD64TaggedHashBase (tweak + 441) sp g)
        (tweakMessageFields link o) cost u ∧ u.regs 0 = btcdAMD64TapTweakTextBase ∧
        (u.regs 3 = 8 ∧ u.regs 1 = 8) ∧ u.regs 7 = sp + word 144 ∧ u.regs 6 = 1 ∧
        u.regs 8 = 1 := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  dsimp only at text ex
  have a1 : readLE s.mem (sp + 80) 8 = 64 := h.know (80, 8, _) (by simp)
  obtain ⟨⟨g0, g1, g2⟩, w0, w1, w2⟩ := tag_words user .tweak tag frame
  dsimp only [TapTag.x86] at g0 g1 g2 w0 w1 w2
  x86_block text
  simp only [zeroAdd, run.stack, a1]
  rw [show tweak + (357#64 + (7#64 + 8492244)) = btcdAMD64TapTweakTagBase by decide,
    show tweak + (357#64 + (7#64 + (7#64 + 8492245))) = btcdAMD64TapTweakTagBase + 8 by decide,
    show tweak + (357#64 + (7#64 + (7#64 + (7#64 + 8492246)))) = btcdAMD64TapTweakTagBase + 16 by
      decide, w0, w1, w2]
  refine ⟨g0, g1, g2, h.get user (by decide), put user h.locals code 152 8 (of_decide_eq_true rfl)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_⟩
  have a2 : readLE m0 (sp + 88) 8 = 64 := seat.holds (88, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a2]
  refine ⟨h.get user (by decide), put user seat code 160 8 (of_decide_eq_true rfl)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_⟩
  have a3 : readLE m1 (sp + 136) 8 = o := seat.holds (136, 8, _) (by simp)
  x86_block text
  simp only [zeroAdd, run.stack, a3]
  refine ⟨h.get user (by decide), put user seat code 144 8 (of_decide_eq_true rfl)
    (by decide) (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_⟩
  x86_block text
  simp only [zeroAdd, run.stack]
  exact ⟨below user seat.frame deep, by dsimp only; decide, _, .refl,
    .asked (seat.forget (by simp)) deep (enters% run) (by decide), rfl, ⟨rfl, rfl⟩, rfl, rfl,
    rfl⟩

/-- The function copies the hash to its frame and to the result area, and
returns. -/
theorem tweakReturn (user : Canonical p)
    (code : Linked p I start (tweak, btcdAMD64TapTweakHash))
    (h : InTweak p H sp g depth I start first (Runs (tweak + 441) sp g) l cost s)
    (at_ : (176, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47)
    (own : GoOwned p H ⟨sp, depth, 264⟩ I (s.regs 0) 32 s.mem) :
    CheckedArrives p s fun u => Runs link (sp + word 184) g u ∧
      ShaReply.argument u.mem (sp + word 184) 32 = ShaReply.argument s.mem (s.regs 0) 32 ∧
      GoLocals writerAssert p H ⟨sp, depth, 264⟩ g I start first tweakArea [] cost u.mem := by
  return_hash s sp user code h own canonical at_ 48 184 176 264

end BtcLean.Impl.ISA.X86.Taproot
