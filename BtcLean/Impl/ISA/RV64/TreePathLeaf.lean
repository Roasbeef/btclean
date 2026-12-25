import BtcLean.Impl.ISA.RV64.ErrorCalls
import BtcLean.Impl.ISA.RV64.TreePathCommit

/-!
  # verifyWitnessProgram looks at the leaf version on RV64

  After a valid commitment the function reads the leaf version. For tapscript
  it asks for an OP_SUCCESS opcode in the script. An unknown leaf version and
  an OP_SUCCESS opcode both end the check with success, unless a policy flag
  makes them an error.

  Checked claims:
  * An error of the parser or of the commitment check is the result.
  * Every leaf version of 0xc0 reaches the scan of the script.
  * Every other leaf version and every OP_SUCCESS opcode reaches the test of
    its policy flag.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn put)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm link data len room : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}

/-- The function has returned to its caller without a change to the memory. -/
abbrev Leaves (sp g link : Word) (s u : State) : Prop :=
  u.pc = link ∧ u.regs 2 = sp + 384 ∧ u.regs 27 = g ∧ u.mem = s.mem

/-- An error of the commitment check is the result. -/
theorem commitRefused (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2280) l cost s) (bad : s.regs 10 ≠ 0)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => Leaves sp g link s u ∧ u.regs 10 = s.regs 10 ∧
      u.regs 11 = s.regs 11 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  rw [ite_eq_left (by simpa using bad)]
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, ⟨even, rfl, h.thread, rfl⟩, trivial⟩

/-- An error of the parser is the result. -/
theorem parseRefused (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2904) l cost s)
    (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => Leaves sp g link s u ∧ u.regs 10 = s.regs 8 ∧
      u.regs 11 = s.regs 9 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  rv_window text ex
  simp only [h.stack, cell]
  exact ⟨get, ⟨even, rfl, h.thread, rfl⟩, trivial⟩

/-- For a tapscript the function looks for an OP_SUCCESS opcode. -/
theorem leafScan (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2280) l cost s) (fine : s.regs 10 = 0)
    (kind : readLE s.mem (sp + 273) 1 = 0xc0) (a0 : (224, 8, data) ∈ l) (a1 : (152, 8, len) ∈ l)
    (a2 : (168, 8, room) ∈ l) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first btcdRV64ScanBase l cost u ∧ u.mem = s.mem ∧
        u.regs 1 = verify + 2312 ∧ u.regs 10 = data ∧ u.regs 11 = len ∧ u.regs 12 = room := by
  have w0 : readLE s.mem (sp + 224) 8 = data := h.know _ a0
  have w1 : readLE s.mem (sp + 152) 8 = len := h.know _ a1
  have w2 : readLE s.mem (sp + 168) 8 = room := h.know _ a2
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by simpa using fine)]
  rv_window text ex
  simp only [h.stack, kind]
  refine ⟨h.get (q := word 273) (of_decide_eq_true rfl), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window text ex
  simp only [h.stack, w0, w1, w2]
  exact ⟨h.get (q := word 224) (of_decide_eq_true rfl),
    h.get (q := word 152) (of_decide_eq_true rfl), h.get (q := word 168) (of_decide_eq_true rfl), _,
    .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl, by change _ + _ = _; decide,
    rfl,
    rfl, rfl⟩

/-- The function tests the policy flag for an unknown leaf version. -/
theorem leafUnknown (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2280) l cost s) (fine : s.regs 10 = 0)
    (other : readLE s.mem (sp + 273) 1 ≠ 0xc0) (at_ : (392, 8, vm) ∈ l)
    (engine : Span (fun x => p.readable x ∧ I x) vm 4) (even : vm.toNat % 8 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first
        (if readLE start vm 4 &&& 0x20000 = 0 then verify + 2498 else verify + 2444) l cost u ∧
        u.mem = s.mem ∧ u.regs 5 = vm := by
  have w0 : readLE s.mem (sp + 392) 8 = vm := h.know _ at_
  have flags : readLE s.mem vm 4 = readLE start vm 4 :=
    h.locals.frame.read (engine.mono fun _ h => h.2)
  obtain ⟨target, goal⟩ : ∃ t, t = if readLE start vm 4 &&& 0x20000 = 0 then verify + 2498
      else verify + 2444 := ⟨_, rfl⟩
  rw [← goal]
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by simpa using fine)]
  rv_window text ex
  simp only [h.stack]
  refine ⟨h.get (q := word 273) (of_decide_eq_true rfl), ?_⟩
  rw [ite_eq_right (by simpa using Ne.symm other)]
  rv_window text ex
  rv_window text ex
  rv_window text ex
  simp only [h.stack]
  refine ⟨h.get (q := word 273) (of_decide_eq_true rfl), ?_⟩
  rw [ite_eq_right (by simpa using Ne.symm other)]
  rv_window text ex
  simp only [h.stack, w0, flags]
  refine ⟨h.get (q := word 392) (of_decide_eq_true rfl), ⟨by omega, engine.mono fun _ h => h.1⟩, ?_⟩
  refine ⟨_, .refl, h.goto ⟨?_, h.stack, h.thread⟩ rfl, rfl, rfl⟩
  rw [goal]
  by_cases zero : readLE start vm 4 &&& 0x20000 = 0
  · simp
  · simp

/-- After an OP_SUCCESS opcode the function tests its policy flag. -/
theorem leafSuccess (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2312) l cost s)
    (hit : s.regs 10 &&& 0xff ≠ 0) (at_ : (392, 8, vm) ∈ l)
    (engine : Span (fun x => p.readable x ∧ I x) vm 4) (even : vm.toNat % 8 = 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first
        (if readLE start vm 4 &&& 0x40000 = 0 then verify + 2396 else verify + 2342) l cost u ∧
        u.mem = s.mem ∧ u.regs 5 = vm := by
  have w0 : readLE s.mem (sp + 392) 8 = vm := h.know _ at_
  have flags : readLE s.mem vm 4 = readLE start vm 4 :=
    h.locals.frame.read (engine.mono fun _ h => h.2)
  obtain ⟨target, goal⟩ : ∃ t, t = if readLE start vm 4 &&& 0x40000 = 0 then verify + 2396
      else verify + 2342 := ⟨_, rfl⟩
  rw [← goal]
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_right (by simpa using hit)]
  rv_window text ex
  simp only [h.stack, w0, flags]
  refine ⟨h.get (q := word 392) (of_decide_eq_true rfl), ⟨by omega, engine.mono fun _ h => h.1⟩, ?_⟩
  refine ⟨_, .refl, h.goto ⟨?_, h.stack, h.thread⟩ rfl, rfl, rfl⟩
  rw [goal]
  by_cases zero : readLE start vm 4 &&& 0x40000 = 0
  · simp
  · simp

/-- Without an OP_SUCCESS opcode a tapscript goes on to its execution. -/
theorem leafPlain (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + 2312) l cost s)
    (none_ : s.regs 10 &&& 0xff = 0) (kind : readLE s.mem (sp + 273) 1 = 0xc0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (verify + 2520) l cost u ∧ u.mem = s.mem := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  rw [ite_eq_left (by simpa using none_)]
  rv_window text ex
  simp only [h.stack, kind]
  refine ⟨h.get (q := word 273) (of_decide_eq_true rfl), ?_⟩
  exact ⟨_, .refl, h.goto ⟨by dsimp only; decide, h.stack, h.thread⟩ rfl, rfl⟩

/-- The two branches that build an error of a policy flag. -/
def policyPlaces : List (Nat × Nat) := [(2342, 2378), (2444, 2480)]

/-- The function builds an error of a policy flag. -/
theorem policyError {k : Nat × Nat} (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + word k.1) l cost s)
    (place : k ∈ policyPlaces) (at_ : (0, 8, link) ∈ l) :
    CheckedArrives p s (Taproot.Raises 424 verifyArea p H sp g depth I start first [(0, 8, link)]
      cost 360 (verify + word k.2)) := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  have seat := h.locals.forget (l' := [(0, 8, link)]) (by simpa using at_)
  dsimp only at text ex
  simp only [policyPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl <;>
  · dsimp only [word]
    rv_error_step h seat text ex code 360
    rv_error_step h seat text ex code 368
    rv_error_step h seat text ex code 376
    rv_window text ex
    exact ⟨_, .refl, ⟨by dsimp only; decide, h.stack, h.thread, seat⟩, by change _ + _ = _; decide,
      by change _ + _ = _; decide, congrArg (· + word 360) h.stack⟩

/-- The function returns the error that it built. -/
theorem policyReject {k : Nat × Nat}
    (code : Linked p I start (verify, btcdRV64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (verify + word k.2) l cost s)
    (place : k ∈ policyPlaces) (at_ : (0, 8, link) ∈ l) (even : link &&& ~~~1 = link) :
    CheckedArrives p s fun u => Leaves sp g link s u ∧ u.regs 10 ≠ 0 := by
  refine from_pc h.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  obtain ⟨get, cell⟩ := h.linkGet at_ (by decide)
  simp only [policyPlaces, List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl <;>
  · dsimp only [word]
    rv_window text ex
    simp only [h.stack, cell]
    exact ⟨get, ⟨even, rfl, h.thread, rfl⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.WitnessTree
