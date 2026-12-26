import BtcLean.Impl.ISA.X86.TreePathCommit

/-!
  # verifyWitnessProgram looks at the leaf version on x86-64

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

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (ReadyIn zeroAdd addZero)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (verify verifyArea InVerify)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm link data len room : Word} {depth cost : Nat}
  {I : Word → Prop} {start first m : Memory} {s : State} {l : Fields}

/-- The function has returned to its caller without a change to the memory. -/
abbrev Leaves (sp g link : Word) (s u : State) : Prop :=
  Runs link (sp + 392) g u ∧ u.mem = s.mem

/-- The machine compares two bytes at the top of a word. -/
theorem other_byte {a : Word} (v : BitVec 8) (other : readLE m a 1 ≠ v.zeroExtend 64) :
    ¬(readLE m a 1 <<< 56 == v.zeroExtend 64 <<< 56) = true := by
  have wide : readLE m a 1 = (m a).zeroExtend 64 := by simp [readLE]
  rw [wide] at other ⊢
  generalize m a = b at other ⊢
  simp only [beq_iff_eq]
  bv_decide

/-- The bit test of the policy flag for an unknown leaf version. -/
theorem policy_17 (x : Word) :
    (!(BitVec.zeroExtend 64 (BitVec.truncate 32 x)).getLsbD 17) = true ↔ x &&& 0x20000 = 0 := by
  bv_decide

/-- The bit test of the policy flag for an OP_SUCCESS opcode. -/
theorem policy_18 (x : Word) :
    (!(BitVec.zeroExtend 64 (BitVec.truncate 32 x)).getLsbD 18) = true ↔ x &&& 0x40000 = 0 := by
  bv_decide

/-- An error of the commitment check is the result. -/
theorem commitRefused (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3082) sp g) l cost s)
    (bad : s.regs 0 ≠ 0) (at_ : (384, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Leaves sp g link s u ∧ u.regs 0 = s.regs 0 ∧
      u.regs 3 = s.regs 3 := by
  have run := h.run
  have back : readLE s.mem (sp + 384) 8 = link := h.know _ at_
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by simpa using bad)]
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 376) (k := 8) (by decide), h.get user (q := 384) (k := 8) (by decide),
    (congrArg BitVec.toNat back).trans_lt canonical, ⟨back, rfl, run.thread, run.low, run.high⟩,
    rfl⟩

/-- An error of the parser is the result. -/
theorem parseRefused (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3799) sp g) l cost s)
    (at_ : (384, 8, link) ∈ l) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Leaves sp g link s u ∧ u.regs 0 = s.regs 2 ∧
      u.regs 3 = s.regs 11 := by
  have run := h.run
  have back : readLE s.mem (sp + 384) 8 = link := h.know _ at_
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [run.stack]
  exact ⟨h.get user (q := 376) (k := 8) (by decide), h.get user (q := 384) (k := 8) (by decide),
    (congrArg BitVec.toNat back).trans_lt canonical, ⟨back, rfl, run.thread, run.low, run.high⟩,
    rfl⟩

/-- For a tapscript the function looks for an OP_SUCCESS opcode. -/
theorem leafScan (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3082) sp g) l cost s)
    (fine : s.regs 0 = 0) (kind : readLE s.mem (sp + 265) 1 = 0xc0) (a0 : (216, 8, data) ∈ l)
    (a1 : (144, 8, len) ∈ l) (a2 : (160, 8, room) ∈ l) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Calls btcdAMD64ScanBase (verify + 3135) sp g) l cost
        u ∧ Enters btcdAMD64ScanBase (verify + 3135) sp g s.mem u ∧ u.regs 0 = data ∧
        u.regs 3 = len ∧ u.regs 1 = room := by
  have w0 : readLE s.mem (sp + 216) 8 = data := h.know _ a0
  have w1 : readLE s.mem (sp + 144) 8 = len := h.know _ a1
  have w2 : readLE s.mem (sp + 160) 8 = room := h.know _ a2
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_right (by simpa using fine)]
  x86_block text
  simp only [zeroAdd, run.stack, kind]
  refine ⟨h.get user (q := 265) (k := 1) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block text
  simp only [zeroAdd, run.stack, w0, w1, w2]
  refine ⟨h.get user (q := 216) (k := 8) (by decide), h.get user (q := 144) (k := 8) (by decide),
    h.get user (q := 160) (k := 8) (by decide), Taproot.below user h.locals.frame deep,
    by dsimp only; decide, _, .refl, ?_⟩
  suffices at_ : Enters btcdAMD64ScanBase (verify + 3135) sp g s.mem _ from
    ⟨.asked h.locals deep at_ (by decide), at_, rfl, rfl, rfl⟩
  exact enters% run

/-- The function tests the policy flag for an unknown leaf version. -/
theorem leafUnknown (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3082) sp g) l cost s)
    (fine : s.regs 0 = 0) (other : readLE s.mem (sp + 265) 1 ≠ 0xc0) (at_ : (392, 8, vm) ∈ l)
    (engine : Span (fun x => p.readable x ∧ I x) vm 4) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first
        (Runs (if readLE start vm 4 &&& 0x20000 = 0 then verify + 3362 else verify + 3284) sp g) l
        cost u ∧ u.mem = s.mem ∧ u.regs 1 = vm := by
  obtain ⟨target, goal⟩ : ∃ t, t = if readLE start vm 4 &&& 0x20000 = 0 then verify + 3362
      else verify + 3284 := ⟨_, rfl⟩
  rw [← goal]
  have w0 : readLE s.mem (sp + 392) 8 = vm := h.know _ at_
  have flags : readLE s.mem vm 4 = readLE start vm 4 :=
    h.locals.frame.read (engine.mono fun _ h => h.2)
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have gap := other_byte (-64) (show readLE s.mem (sp + 265) 1 ≠ _ by
    rwa [show (-64 : BitVec 8).zeroExtend 64 = 0xc0 by decide])
  have g265 := h.get user (q := 265) (k := 1) (by decide)
  x86_block text
  rw [ite_eq_right (by simpa using fine)]
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨g265, ?_⟩
  rw [ite_eq_right gap]
  x86_block text
  x86_block text
  x86_block text
  simp only [zeroAdd, run.stack]
  refine ⟨g265, ?_⟩
  rw [ite_eq_right gap]
  x86_block text
  simp only [zeroAdd, addZero, run.stack, w0, flags]
  have test := policy_17 (readLE start vm 4)
  refine ⟨h.get user (q := 392) (k := 8) (by decide),
    user.read (engine.mono fun _ h => h.1), ?_, _, .refl,
    h.goto (run.next ?_ ⟨rfl, rfl, rfl, rfl⟩) rfl, rfl, rfl⟩ <;> dsimp only
  · split <;> decide
  rw [goal]
  by_cases zero : readLE start vm 4 &&& 0x20000 = 0
  · rw [ite_eq_left zero, ite_eq_left (test.mpr zero)]
    decide
  rw [ite_eq_right zero, ite_eq_right fun yes => zero (test.mp yes)]
  decide

/-- After an OP_SUCCESS opcode the function tests its policy flag. -/
theorem leafSuccess (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3135) sp g) l cost s)
    (hit : s.regs 0 = 1) (at_ : (392, 8, vm) ∈ l)
    (engine : Span (fun x => p.readable x ∧ I x) vm 4) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first
        (Runs (if readLE start vm 4 &&& 0x40000 = 0 then verify + 3234 else verify + 3156) sp g) l
        cost u ∧ u.mem = s.mem ∧ u.regs 1 = vm := by
  obtain ⟨target, goal⟩ : ∃ t, t = if readLE start vm 4 &&& 0x40000 = 0 then verify + 3234
      else verify + 3156 := ⟨_, rfl⟩
  rw [← goal]
  have w0 : readLE s.mem (sp + 392) 8 = vm := h.know _ at_
  have flags : readLE s.mem vm 4 = readLE start vm 4 :=
    h.locals.frame.read (engine.mono fun _ h => h.2)
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_right (by rw [hit]; decide)]
  x86_block text
  simp only [zeroAdd, addZero, run.stack, w0, flags]
  have test := policy_18 (readLE start vm 4)
  refine ⟨h.get user (q := 392) (k := 8) (by decide),
    user.read (engine.mono fun _ h => h.1), ?_, _, .refl,
    h.goto (run.next ?_ ⟨rfl, rfl, rfl, rfl⟩) rfl, rfl, rfl⟩ <;> dsimp only
  · split <;> decide
  rw [goal]
  by_cases zero : readLE start vm 4 &&& 0x40000 = 0
  · rw [ite_eq_left zero, ite_eq_left (test.mpr zero)]
    decide
  rw [ite_eq_right zero, ite_eq_right fun yes => zero (test.mp yes)]
  decide

/-- Without an OP_SUCCESS opcode a tapscript goes on to its execution. -/
theorem leafPlain (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 3135) sp g) l cost s)
    (none_ : s.regs 0 = 0) (kind : readLE s.mem (sp + 265) 1 = 0xc0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Runs (verify + 3386) sp g) l cost u ∧
        u.mem = s.mem := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  rw [ite_eq_left (by rw [none_]; decide)]
  x86_block text
  simp only [zeroAdd, run.stack, kind]
  refine ⟨h.get user (q := 265) (k := 1) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, h.goto (run.next (by change _ + _ = _; decide)
    ⟨rfl, rfl, rfl, rfl⟩) rfl, rfl⟩

end BtcLean.Impl.ISA.X86.WitnessTree
