import BtcLean.Impl.ISA.RV64.TreePathParse

/-!
  # verifyWitnessProgram keeps the parsed control block on RV64

  parseControlBlockFields returns seven words in registers. The function stores
  them in its frame and copies the structure of 56 bytes to a second place.

  Checked claims:
  * After the copy the frame holds the seven words of the structure.
  * With a nil error the run continues at the commitment check, and otherwise
    at the exit that returns the error.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn put)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm wit cap link : Word} {depth cost k : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The results of the parser in the frame. -/
abbrev results (r : Nat → Word) (l : Fields) : Fields :=
  (352, 8, r 17) :: (344, 8, r 16) :: (336, 8, r 15) :: (329, 1, r 14 &&& 0xff) ::
    (328, 1, r 13 &&& 0xff) :: (320, 8, r 12) :: (312, 8, r 11) :: (304, 8, r 10) :: l

/-- The structure at its second place. The word `x` holds the parity and the
leaf version. -/
abbrev parts (r : Nat → Word) (x : Word) (l : Fields) : Fields :=
  (296, 8, r 17) :: (288, 8, r 16) :: (280, 8, r 15) :: (272, 8, x) :: (264, 8, r 12) ::
    (256, 8, r 11) :: (248, 8, r 10) :: (328, 8, x) :: results r l

/-- The function stores the seven results. -/
theorem storeParts (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2136) (counted link vm wit cap k) cost s) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (verify + 2162)
        (results s.regs (counted link vm wit cap k)) cost u ∧
        u.regs 10 = sp + word 248 ∧ u.regs 6 = sp + word 304 ∧ u.regs 8 = s.regs 8 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  simp only [h.stack]
  refine put h.locals code 304 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 312 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 320 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 328 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => Taproot.read_low q _ _) fun m3 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 329 1 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun q => Taproot.read_low q _ _) fun m4 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 336 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m5 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 344 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m6 seat text => ?_
  rv_window text ex
  simp only [h.stack]
  refine put seat code 352 8 (of_decide_eq_true rfl) (by decide) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m7 seat text => ?_
  rv_until text ex 2162
  simp only [h.stack]
  exact ⟨_, .refl, ⟨rfl, h.stack, h.thread, seat⟩, rfl, rfl, rfl⟩

private theorem shifted (sp : Word) : ∀ a, sp + word a + 8 = sp + word (a + 8) ∧
    sp + word a + 16 = sp + word (a + 16) ∧ sp + word a + 24 = sp + word (a + 24) ∧
    sp + word a + 32 = sp + word (a + 32) ∧ sp + word a + 40 = sp + word (a + 40) ∧
    sp + word a + 48 = sp + word (a + 48) := fun a => by
  have one (b : Nat) : sp + word a + word b = sp + word (a + b) := by
    rw [BitVec.add_assoc, word, word, word, BitVec.ofNat_add]
  exact ⟨one 8, one 16, one 24, one 32, one 40, one 48⟩

/-- Copy one word of the structure. -/
local macro "copy_word " seat:ident code:ident text:ident ex:ident src:ident dst:ident
    shift:ident at_:num into_:num val:term:max : tactic =>
  `(tactic|
    (rv_window $text $ex
     try simp only [$src:ident, $dst:ident, $shift:ident, Nat.reduceAdd]
     refine ⟨($seat).frame.get (of_decide_eq_true rfl), ?_⟩
     have seen := ($seat).holds ($at_, 8, $val) (by simp)
     dsimp only at seen
     rw [seen]
     clear seen
     refine put $seat $code $into_ 8 (of_decide_eq_true rfl) (by decide) (by decide)
       (fun _ => Scan.read_eight _ _ _)
       fun m $seat $text => ?_))

/-- The function copies the first three words. -/
theorem copyHead {r : Nat → Word} {x : Word}
    (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2162)
      ((328, 8, x) :: results r (counted link vm wit cap k)) cost s)
    (dst : s.regs 10 = sp + word 248) (src : s.regs 6 = sp + word 304) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (verify + 2186) ((264, 8, r 12) :: (256, 8, r 11) ::
        (248, 8, r 10) :: (328, 8, x) :: results r (counted link vm wit cap k)) cost u ∧
        ∀ i, 6 ≤ i → u.regs i = s.regs i := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have shift := shifted sp
  have seat := h.locals
  copy_word seat code text ex src dst shift 304 248 (r 10)
  copy_word seat code text ex src dst shift 312 256 (r 11)
  copy_word seat code text ex src dst shift 320 264 (r 12)
  exact ⟨_, .refl, ⟨rfl, h.stack, h.thread, seat⟩, fun i low => by
    simp [Btcd.RiscV.put, show i ≠ 5 by omega]⟩

/-- The function copies the other four words and tests the error. -/
theorem copyTail {r : Nat → Word} {x : Word}
    (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2186) ((264, 8, r 12) :: (256, 8, r 11) ::
      (248, 8, r 10) :: (328, 8, x) :: results r (counted link vm wit cap k)) cost s)
    (dst : s.regs 10 = sp + word 248) (src : s.regs 6 = sp + word 304) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (if s.regs 8 = 0 then verify + 2222 else verify + 2904)
        (parts r x (counted link vm wit cap k)) cost u ∧ ∀ i, 6 ≤ i → u.regs i = s.regs i := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have shift := shifted sp
  have seat := h.locals
  copy_word seat code text ex src dst shift 328 272 x
  copy_word seat code text ex src dst shift 336 280 (r 15)
  copy_word seat code text ex src dst shift 344 288 (r 16)
  copy_word seat code text ex src dst shift 352 296 (r 17)
  rv_window text ex
  refine ⟨_, .refl, ⟨?_, h.stack, h.thread, seat⟩, fun i low => by
    simp [Btcd.RiscV.put, show i ≠ 5 by omega]⟩
  dsimp only
  by_cases zero : s.regs 8 = 0
  · rw [ite_eq_left zero]
    simp [zero]
  · rw [ite_eq_right zero]
    simp only [bne_iff_ne, ne_eq, zero, not_false_eq_true, ite_true]
    decide

/-- The function copies the structure and tests the error. -/
theorem copyParts {r : Nat → Word}
    (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2162)
      (results r (counted link vm wit cap k)) cost s)
    (dst : s.regs 10 = sp + word 248) (src : s.regs 6 = sp + word 304) :
    CheckedArrives p s fun u => ∃ x,
      InVerify p H sp g depth I start first (if s.regs 8 = 0 then verify + 2222 else verify + 2904)
        (parts r x (counted link vm wit cap k)) cost u ∧ ∀ i, 6 ≤ i → u.regs i = s.regs i := by
  obtain ⟨x, hx⟩ : ∃ x, readLE s.mem (sp + word 328) 8 = x := ⟨_, rfl⟩
  have full : InVerify p H sp g depth I start first (verify + 2162)
      ((328, 8, x) :: results r (counted link vm wit cap k)) cost s :=
    { h with
      locals := { h.locals with
        holds := List.forall_mem_cons.mpr ⟨hx, h.locals.holds⟩
        inside := List.forall_mem_cons.mpr
          ⟨(by decide : 328 + 8 ≤ 424), h.locals.inside⟩ } }
  obtain ⟨t, path, ht, same⟩ := copyHead code full dst src
  obtain ⟨u, next, hu, rest⟩ := copyTail code ht ((same 10 (by decide)).trans dst)
    ((same 6 (by decide)).trans src)
  rw [same 8 (by decide)] at hu
  exact ⟨u, path.trans next, x, hu, fun i low => (rest i low).trans (same i low)⟩

end BtcLean.Impl.ISA.RV64.WitnessTree
