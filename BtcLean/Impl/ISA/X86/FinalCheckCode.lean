import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.LoopErrors

/-!
  # The code of btcd's CheckErrorCondition on x86-64

  After the last script CheckErrorCondition looks at the main stack. The rules
  for a witness program ask for exactly one item, and the other rules ask for at
  least one. PopBool then takes the top item off the stack.

  Checked claims:
  * Each block does what this module says, for every number of items.
-/

namespace BtcLean.Impl.ISA.X86.FinalCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (Fills)

set_option maxRecDepth 65536

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64CheckErrorConditionBase

/-- The frame of the function and its argument slots. -/
abbrev layout : Layout := ⟨48, 16⟩

/-- What the engine says about the final stack. The flag `clean` asks for exactly
one item. Without it the engine has no witness program, or its version is not zero. In a
spend by the key path of Taproot the function returns before it looks at the stack, so that
case is not here. -/
def Rules (p : Permissions) (vm : Word) (m : Memory) (final : Bool) : Bool → Prop
  | false => (readLE m vm 4).getLsbD 5 = false ∧ readLE m (vm + 424) 8 = 0 ∧
      (final = false ∨ readLE m (vm + 392) 8 = 0 ∨ readLE m (vm + 384) 8 ≠ 0)
  | true => (readLE m vm 4).getLsbD 5 = false ∧ final = true ∧ readLE m (vm + 392) 8 ≠ 0 ∧
      ((readLE m (vm + 424) 8 = 0 ∧ readLE m (vm + 384) 8 = 0) ∨
        (readLE m (vm + 424) 8 ≠ 0 ∧ readLE m (vm + 384) 8 ≠ 0 ∧
          UserSpan p.readable (readLE m (vm + 424) 8 + 64) 1 ∧
          readLE m (readLE m (vm + 424) 8 + 64) 1 = 0))

/-- The engine is behind the last script. -/
def Behind (vm : Word) (m : Memory) : Prop :=
  (readLE m (vm + 136) 8).toInt ≤ (readLE m (vm + 152) 8).toInt

variable {p : Permissions} {H : GoHeap} {sp g link vm : Word} {depth cost n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {clean final : Bool}

/-- The bit of a flag that is off. -/
theorem flag_bit {w : Word} (h : w.getLsbD 5 = false) :
    (if ((w.truncate 32).zeroExtend 64).getLsbD 5 = true then (1 : Word) else 0) = 0 := by
  rw [ite_eq_right]
  simpa using h

/-- Without a Taproot context and with no flag the test sees zero. -/
theorem flag_off (w : Word) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&& ~~~255 ||| 0 |||
          (0 &&& ~~~255 ||| 0))))))) == 0) = true := by
  bv_decide

/-- With a Taproot context but no flag the test sees one. -/
theorem flag_tap (w v : Word) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&& ~~~255 ||| 0 |||
          (v &&& ~~~255 ||| 1))))))) == 0) = false := by
  bv_decide

/-- The number of items as the function compares it. -/
private theorem count32 (few : n < 2 ^ 31) :
    (BitVec.truncate 32 (word n)).toNat = n := by
  simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The test for one item. -/
private theorem one_test (few : n < 2 ^ 31) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (word n)) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 (1 : Word))) = decide (n = 1) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro same
    have := congrArg BitVec.toNat same
    rw [show (1 : Word) = BitVec.ofNat 64 1 from rfl] at this
    simp only [word, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  · rintro rfl
    rfl

/-- The rules pass, or a witness program left the wrong number of items. -/
theorem looks (h : Kept p H layout sp g depth I start first [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (run : Runs here (sp + word 48) g s) (r0 : s.regs 0 = vm)
    (r3 : s.regs 3 = if final then 1 else 0) (read : Span p.readable vm 440)
    (known : ∀ m, Kept p H layout sp g depth I start first [(48, 8, link)] 0 m → Behind vm m ∧
      Rules p vm m final clean ∧ readLE m (vm + 296) 8 = word n) (few : n < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ off, Runs (here + word off) sp g u ∧ u.regs 0 = vm ∧
      Kept p H layout sp g depth I start first [(48, 8, link)] 0 u.mem ∧
      ((off = 292 ∧ (clean = true → n = 1)) ∨
        ((off = 118 ∨ off = 229) ∧ clean = true ∧ n ≠ 1)) := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 48 40 [(48, 8, link)]
  rename_i m0 k0
  clear k0
  subst r0
  have get (off n : Nat) (le : off + n ≤ 440) := (user.read read).field off n le
  obtain ⟨behind, rules, count⟩ := known _ k
  have flags := user.read (p := p) (by simpa using read.field 0 4 (by decide))
  have over {A B : Word} (a : readLE m0 (s.regs 0 + 136) 8 = A)
      (b : readLE m0 (s.regs 0 + 152) 8 = B) : ¬decide (B.toInt < A.toInt) = true := by
    unfold Behind at behind
    rw [a, b] at behind
    simpa using behind
  refine ⟨get 424 8 (by decide), ?_⟩
  cases clean with
  | false =>
    obtain ⟨flag, tap, which⟩ := rules
    rw [tap, ite_eq_left (by decide)]
    go_step text 292 run [r3]
    refine ⟨get 152 8 (by decide), get 136 8 (by decide), ?_⟩
    rw [ite_eq_right (over rfl rfl)]
    cases final with
    | false =>
      change s.regs 3 = 0 at r3
      go_step text 292 run [r3]
      rw [ite_eq_left (by decide)]
      go_step text 292 run [r3]
      refine ⟨flags, ?_⟩
      rw [ite_eq_left (by decide)]
      exact ⟨by dsimp only; decide, _, .refl, 292, ⟨by dsimp only; decide, rfl,
        run.thread, run.low, run.high⟩, rfl, k, by simp⟩
    | true =>
      change s.regs 3 = 1 at r3
      go_step text 292 run [r3]
      rw [ite_eq_right (by decide)]
      go_step text 292 run [r3]
      refine ⟨get 392 8 (by decide), ?_⟩
      by_cases none : readLE m0 (s.regs 0 + 392) 8 = 0
      swap
      · have version := (which.resolve_left nofun).resolve_left none
        rw [ite_eq_right (by simpa using none)]
        go_step text 292 run [r3]
        refine ⟨get 384 8 (by decide), ?_⟩
        rw [ite_eq_left (by simpa using version)]
        go_step text 292 run [r3]
        go_step text 292 run [r3]
        refine ⟨flags, ?_⟩
        rw [ite_eq_right (by decide), flag_bit flag]
        go_step text 292 run [r3]
        rw [ite_eq_left (flag_off _)]
        exact ⟨by dsimp only; decide, _, .refl, 292, ⟨by dsimp only; decide, rfl,
          run.thread, run.low, run.high⟩, rfl, k, by simp⟩
      rw [none, ite_eq_left (by decide)]
      go_step text 292 run [r3]
      go_step text 292 run [r3]
      refine ⟨flags, ?_⟩
      rw [ite_eq_right (by decide), flag_bit flag]
      go_step text 292 run [r3]
      rw [ite_eq_left (flag_off _)]
      exact ⟨by dsimp only; decide, _, .refl, 292, ⟨by dsimp only; decide, rfl,
        run.thread, run.low, run.high⟩, rfl, k, by simp⟩
  | true =>
    obtain ⟨flag, rfl, some, which⟩ := rules
    change s.regs 3 = 1 at r3
    rcases which with ⟨tap, version⟩ | ⟨tap, version, access, must⟩
    · rw [tap, ite_eq_left (by decide)]
      go_step text 292 118 run [r3]
      refine ⟨get 152 8 (by decide), get 136 8 (by decide), ?_⟩
      rw [ite_eq_right (over rfl rfl)]
      go_step text 292 118 run [r3]
      rw [ite_eq_right (by decide)]
      go_step text 292 118 run [r3]
      refine ⟨get 392 8 (by decide), ?_⟩
      rw [ite_eq_right (by simpa using some)]
      go_step text 292 118 run [r3]
      refine ⟨get 384 8 (by decide), ?_⟩
      rw [version, ite_eq_right (by decide)]
      go_step text 292 118 run [r3]
      refine ⟨get 296 8 (by decide), ?_⟩
      rw [count, one_test few]
      by_cases one : n = 1
      · rw [ite_eq_right (by simp [one])]
        go_step text 292 118 run [r3]
        go_step text 292 118 run [r3]
        refine ⟨flags, ?_⟩
        rw [ite_eq_right (by decide), flag_bit flag]
        go_step text 292 run [r3]
        rw [ite_eq_left (flag_off _)]
        exact ⟨by dsimp only; decide, _, .refl, 292, ⟨by dsimp only; decide, rfl,
          run.thread, run.low, run.high⟩, rfl, k, by simp [one]⟩
      · rw [ite_eq_left (by simp [one])]
        exact ⟨by dsimp only; decide, _, .refl, 118, ⟨by dsimp only; decide, rfl,
          run.thread, run.low, run.high⟩, rfl, k, by simp [one]⟩
    · rw [ite_eq_right (by simpa using tap)]
      go_step text 292 229 run [r3]
      refine ⟨access, ?_⟩
      rw [must, ite_eq_left (by decide)]
      go_step text 292 229 run [r3]
      refine ⟨get 152 8 (by decide), get 136 8 (by decide), ?_⟩
      rw [ite_eq_right (over rfl rfl)]
      go_step text 292 229 run [r3]
      rw [ite_eq_right (by decide)]
      go_step text 292 229 run [r3]
      refine ⟨get 392 8 (by decide), ?_⟩
      rw [ite_eq_right (by simpa using some)]
      go_step text 292 229 run [r3]
      refine ⟨get 384 8 (by decide), ?_⟩
      rw [ite_eq_left (by simpa using version)]
      go_step text 292 229 run [r3]
      go_step text 292 229 run [r3]
      refine ⟨flags, ?_⟩
      rw [ite_eq_right (by decide), flag_bit flag,
        ite_eq_left (t := (1 : Word)) (by simpa using tap)]
      go_step text 292 229 run [r3]
      rw [ite_eq_right (by rw [flag_tap]; decide)]
      go_step text 292 229 run [r3]
      refine ⟨get 296 8 (by decide), ?_⟩
      rw [count, one_test few]
      by_cases one : n = 1
      · rw [ite_eq_left (by simp [one])]
        exact ⟨by dsimp only; decide, _, .refl, 292, ⟨by dsimp only; decide, rfl,
          run.thread, run.low, run.high⟩, rfl, k, by simp [one]⟩
      · rw [ite_eq_right (by simp [one])]
        exact ⟨by dsimp only; decide, _, .refl, 229, ⟨rfl, rfl,
          run.thread, run.low, run.high⟩, rfl, k, by simp [one]⟩

/-- The function asks for the top item. -/
theorem asks (h : Kept p H layout sp g depth I start s.mem [(48, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 292) sp g s) (r0 : s.regs 0 = vm)
    (read : Span p.readable vm 440) (count : readLE s.mem (vm + 288 + 8) 8 = word n)
    (few : n < 2 ^ 31) (some : 0 < n) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem [(48, 8, link)] 0 m ∧
      Enters btcdAMD64PopBoolBase (here + 314) sp g m u ∧ u.regs 0 = vm + 288 := by
  have ex := code.1
  have text := code.now h.frame
  have k := h
  dsimp only at text ex
  refine from_pc run.pc ?_
  subst r0
  rw [show s.regs 0 + 288 + 8 = s.regs 0 + 296 by rw [BitVec.add_assoc]; rfl] at count
  go_step text run [count]
  refine ⟨(user.read read).field 296 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, BitVec.toInt_eq_toNat_of_lt (by rw [count32 few]; omega), count32 few]
    omega)]
  go_step text run [run.stack]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- An empty stack is an error. -/
theorem empty (h : Kept p H layout sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (run : Runs (here + word 292) sp g s) (r0 : s.regs 0 = vm)
    (read : Span p.readable vm 440) (count : readLE s.mem (vm + 288 + 8) 8 = word 0) :
    CheckedArrives p s fun u => Runs (here + word 409) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  subst r0
  rw [show s.regs 0 + 288 + 8 = s.regs 0 + 296 by rw [BitVec.add_assoc]; rfl] at count
  go_step text run [count]
  refine ⟨(user.read read).field 296 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, rfl⟩

/-- For a true item the function returns nil. -/
theorem accepts (h : Kept p H layout sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 314) sp g s) (r3 : s.regs 3 = 0)
    (r0 : (s.regs 0).truncate 8 = 1#8) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 48#64) 8 = link := k.holds (48, 8, link) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [ite_eq_right (by decide)]
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [back]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

/-- A false item is an error. -/
theorem refuses (h : Kept p H layout sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CheckErrorCondition))
    (run : Runs (here + 314) sp g s) (r3 : s.regs 3 = 0) (r0 : (s.regs 0).truncate 8 = 0#8) :
    CheckedArrives p s fun u => Runs (here + word 334) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r3]
  rw [ite_eq_right (by decide)]
  go_step text run [r0]
  rw [ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread,
    run.low, run.high⟩, rfl⟩

/-- From offset `off` the function returns the script error in RAX. -/
def Ends (off : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
    {start first : Memory} {s : State},
    Linked p I start (here, btcdAMD64CheckErrorCondition) → Canonical p →
    link.toNat < 2 ^ 47 →
    Kept p H layout sp g depth I start first [(48, 8, link)] cost s.mem →
    Runs (here + word off) sp g s →
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧
      u.regs 0 = btcdAMD64ErrorITabBase ∧ u.mem = s.mem

/-- Decode the stores of an error block. -/
macro (name := checkFill) "check_fill" : tactic => `(tactic| (
  intro p H sp g link depth cost I start first s linked user deep h run
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 16 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 24 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 32 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, _, _, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    rfl, rfl⟩))

/-- Decode the return of an error. -/
macro (name := checkEnd) "check_end" : tactic => `(tactic| (
  intro p H sp g link depth cost I start first s linked user canonical h run
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 48#64) 8 = link := h.holds (48, 8, link) (.head _)
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd, back]
  exact ⟨h.get user 40 8 (by decide), h.get user 48 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩))

/-- The error for the number of items after a script of version zero. -/
theorem crowded_old : Fills here btcdAMD64CheckErrorCondition layout 118 165 16 := by check_fill

/-- Its return. -/
theorem crowded_old_ends : Ends 165 := by check_end

/-- The error for the number of items after a tapscript. -/
theorem crowded_tap : Fills here btcdAMD64CheckErrorCondition layout 229 276 16 := by check_fill

/-- Its return. -/
theorem crowded_tap_ends : Ends 276 := by check_end

/-- The error for a false item. -/
theorem false_fills : Fills here btcdAMD64CheckErrorCondition layout 334 381 16 := by check_fill

/-- Its return. -/
theorem false_ends : Ends 381 := by check_end

/-- The error for an empty stack. -/
theorem empty_fills : Fills here btcdAMD64CheckErrorCondition layout 409 456 16 := by check_fill

/-- Its return. -/
theorem empty_ends : Ends 456 := by check_end

end BtcLean.Impl.ISA.X86.FinalCheck
