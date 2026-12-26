import BtcLean.Impl.ISA.X86.FrameMove
import BtcLean.Impl.ISA.X86.TreePathParse

/-!
  # verifyWitnessProgram keeps the parsed control block on x86-64

  parseControlBlockFields returns eight words in registers and the error in two
  argument slots. The function stores the words in its frame and copies the
  structure of 56 bytes to a second place with four vector moves. The last two
  moves overlap.

  Checked claims:
  * After the copy the frame holds the words of the structure.
  * With a nil error the run continues at the commitment check, and otherwise
    at the exit that returns the error.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (read_low)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (ReadyIn putWordsAt view zeroAdd addZero)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify verifyArea InVerify)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm wit cap link : Word} {depth cost k : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The results of the parser in the frame. -/
abbrev results (r : Nat → Word) (l : Fields) : Fields :=
  (344, 8, r 10) :: (336, 8, r 9) :: (328, 8, r 8) :: (321, 1, r 6 &&& 0xff) ::
    (320, 1, r 7 &&& 0xff) :: (312, 8, r 1) :: (304, 8, r 3) :: (296, 8, r 0) :: l

/-- The structure at its second place. The word `x` holds the parity and the
leaf version. -/
abbrev parts (r : Nat → Word) (x : Word) (l : Fields) : Fields :=
  (280, 8, r 9) :: (288, 8, r 10) :: (272, 8, r 8) :: (256, 8, r 1) :: (264, 8, x) ::
    (240, 8, r 0) :: (248, 8, r 3) :: (320, 8, x) :: results r l

/-- The function stores the results and loads the error. -/
theorem storeParts (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 2821) sp g)
      (counted link vm wit cap k) cost s) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Runs (verify + 2894) sp g)
        (results s.regs (counted link vm wit cap k)) cost u ∧
        u.regs 2 = readLE s.mem sp 8 ∧ u.regs 11 = readLE s.mem (sp + 8) 8 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have e0 := h.get user (q := 0) (k := 8) (by decide)
  have e1 := h.get user (q := 8) (k := 8) (by decide)
  rw [addZero] at e0
  x86_block text
  simp only [zeroAdd, addZero, run.stack]
  refine ⟨e0, e1, ?_⟩
  refine Taproot.put user h.locals code 296 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 304 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 312 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 320 1 (of_decide_eq_true rfl) (by decide)
    (fun q => read_low q _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 321 1 (of_decide_eq_true rfl) (by decide)
    (fun q => read_low q _ _) fun m4 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 328 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 336 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user seat code 344 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by change _ + _ = _; decide, run.stack, run.thread, run.low, run.high⟩, seat⟩, rfl, rfl⟩

/-- The function copies the structure and tests the error. -/
theorem copyParts {r : Nat → Word} (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 2894) sp g)
      (results r (counted link vm wit cap k)) cost s) :
    CheckedArrives p s fun u => ∃ x,
      InVerify p H sp g depth I start first
        (Runs (if s.regs 2 = 0 then verify + 2957 else verify + 3799) sp g)
        (parts r x (counted link vm wit cap k)) cost u ∧ u.regs 0 = sp + word 240 ∧
        u.regs 2 = s.regs 2 ∧ u.regs 11 = s.regs 11 := by
  obtain ⟨x, hx⟩ : ∃ x, readLE s.mem (sp + word 320) 8 = x := ⟨_, rfl⟩
  have seat : GoLocals writerAssert p H ⟨sp, depth, 424⟩ g I start first verifyArea
      ((320, 8, x) :: results r (counted link vm wit cap k)) cost s.mem :=
    { h.locals with
      holds := List.forall_mem_cons.mpr ⟨hx, h.locals.holds⟩
      inside := List.forall_mem_cons.mpr ⟨(by decide : 320 + 8 ≤ 424), h.locals.inside⟩ }
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have c0 : readLE s.mem (sp + 296) 8 = r 0 := seat.holds (296, 8, _) (by simp)
  have c1 : readLE s.mem (sp + (296 + 8)) 8 = r 3 := seat.holds (304, 8, _) (by simp)
  vec_move run user seat text code c0 c1 296 240 m1
  have c2 : readLE m1 (sp + (296 + 16)) 8 = r 1 := seat.holds (312, 8, _) (by simp)
  have c3 : readLE m1 (sp + (296 + (16 + 8))) 8 = x := seat.holds (320, 8, _) (by simp)
  vec_move run user seat text code c2 c3 312 256 m2
  have c4 : readLE m2 (sp + (296 + 32)) 8 = r 8 := seat.holds (328, 8, _) (by simp)
  have c5 : readLE m2 (sp + (296 + (32 + 8))) 8 = r 9 := seat.holds (336, 8, _) (by simp)
  vec_move run user seat text code c4 c5 328 272 m3
  have seat := seat.forget (l' := (272, 8, r 8) :: (256, 8, r 1) :: (264, 8, x) ::
    (240, 8, r 0) :: (248, 8, r 3) :: (320, 8, x) :: results r (counted link vm wit cap k))
    fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      exact .tail _ (.tail _ mem)
  have c6 : readLE m3 (sp + (296 + 40)) 8 = r 9 := seat.holds (336, 8, _) (by simp)
  have c7 : readLE m3 (sp + (296 + (40 + 8))) 8 = r 10 := seat.holds (344, 8, _) (by simp)
  vec_move run user seat text code c6 c7 336 280 m4
  x86_block text
  refine ⟨?_, _, .refl, x, ⟨⟨?_, run.stack, run.thread, run.low, run.high⟩, seat⟩, rfl, rfl, rfl⟩
  · dsimp only
    split <;> decide
  · dsimp only
    by_cases zero : s.regs 2 = 0
    · rw [ite_eq_left zero, ite_eq_right (by simp [zero])]
      decide
    rw [ite_eq_right zero, ite_eq_left (by simpa using zero)]
    decide

end BtcLean.Impl.ISA.X86.WitnessTree
