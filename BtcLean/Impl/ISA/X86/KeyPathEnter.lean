import BtcLean.Impl.ISA.ProgramImages
import BtcLean.Impl.ISA.WitnessSize
import BtcLean.Impl.ISA.X86.TaprootSpendRun

/-!
  # verifyWitnessProgram enters the Taproot case on x86-64

  For version one and a program of 32 bytes the function first computes the
  serialized size of the witness. A spend by the output key does not use this
  size.

  Checked claims:
  * With the Taproot rule on and at least one witness item, every run reaches
    the loop over the items.
  * The loop ends after the last item.
  * The function then asks for a new object for the Taproot data of the engine.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span slot_four)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Taproot (itemSize itemSizes prefixSize witnessBudget)
open BtcLean.Impl.ISA.X86.Taproot (ReadyIn zeroAdd addZero)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of verifyWitnessProgram. -/
abbrev verify : Word := btcdAMD64VerifyWitnessProgramBase

/-- The parts of the stack that the function may change: its frame, and the
slots for its arguments in the frame of the caller. The return address lies
between them. -/
def verifyArea : List (Nat × Nat) := [(0, 384), (392, 32)]

/-- The words that the function saves at its entry, and its return address. -/
abbrev entered (link vm wit count cap : Word) : Fields :=
  [(400, 8, wit), (408, 8, count), (416, 8, cap), (392, 8, vm), (384, 8, link)]

/-- The state of verifyWitnessProgram with one control state. -/
abbrev InVerify := ReadyIn 424 verifyArea

variable {p : Permissions} {H : GoHeap} {sp g link vm wit cap prog : Word}
  {depth n : Nat} {I : Word → Prop} {start first m : Memory} {s : State} {l : Fields}
  {r : Nat → Word}

/-- The function enters its frame and saves its arguments. -/
theorem keyEnter (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs verify (sp + word 384) g)
      [(384, 8, link)] 0 s) (engine : s.regs 0 = vm) (list : s.regs 3 = wit)
    (count : s.regs 1 = word n) (more : s.regs 7 = cap) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Runs (verify + 61) sp g)
        (entered link vm wit (word n) cap) 0 u ∧
        u.regs 0 = vm ∧ u.regs 3 = wit ∧ u.regs 1 = word n := by
  have run := h.run
  refine from_pc run.pc ?_
  have frame := h.locals.frame
  have text := code.now frame
  have ex := code.1
  have bound := frame.bound
  have guard := frame.guard
  have top := (frame.held.base frame.held.write).1
  dsimp only at bound text ex top
  have less : (sp + word 384 + -256).toNat = sp.toNat + 128 := by
    rw [show sp + word 384 + -256 = sp + word 128 by simp only [word]; bv_decide, word,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have bp : sp + word 384 - 8 = sp + word 376 := by simp only [word]; bv_decide
  have base : sp + word 376 - 376 = sp := BitVec.add_sub_cancel _ _
  have low := h.locals
  x86_block text
  simp only [zeroAdd, run.stack, run.thread]
  rw [show readLE s.mem (g + 16) 8 = _ from frame.read guard.2.2]
  refine ⟨user.read guard.2.1, ?_⟩
  erw [ite_eq_right (Execute.above (by rw [less]; omega))]
  x86_block text
  simp only [run.stack, bp]
  refine Taproot.put user low code 376 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m0 seat text => ?_
  have seat := seat.forget (l' := [(384, 8, link)]) fun _ => .tail _
  x86_block text
  simp only [zeroAdd, base, engine]
  refine Taproot.put user seat code 392 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m1 seat text => ?_
  x86_block text
  simp only [zeroAdd, more]
  refine Taproot.put user seat code 416 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m2 seat text => ?_
  x86_block text
  simp only [zeroAdd, count]
  refine Taproot.put user seat code 408 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m3 seat text => ?_
  x86_block text
  simp only [zeroAdd, list]
  refine Taproot.put user seat code 400 8 (of_decide_eq_true rfl) (by decide)
    (fun _ => Scan.read_eight _ _ _) fun m4 seat text => ?_
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨by change _ + _ = _; decide, rfl, run.thread, run.low, run.high⟩, seat⟩,
    engine, list, count⟩

set_option maxHeartbeats 600000 in
-- The route passes ten branches in one run.
/-- With the Taproot rule on, a program of version one with 32 bytes takes the
function to the size of the witness. -/
theorem keyRoute (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 61) sp g) l 0 s)
    (engine : s.regs 0 = vm) (read : Span p.readable vm 440) (input : Span I vm 440)
    (program : readLE start (vm + 392) 8 = prog ∧ readLE start (vm + 400) 8 = 32)
    (some_ : prog ≠ 0) (version : readLE start (vm + 384) 8 = 1)
    (plain : readLE start (vm + 82) 1 = 0) (active : readLE start vm 4 &&& 65536 ≠ 0) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Runs (verify + 1428) sp g) l 0 u ∧
        u.regs 3 = s.regs 3 ∧ u.regs 1 = s.regs 1 := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have get (off n : Nat) (fits : off + n ≤ 440) := h.locals.frame.read (input.field off n fits)
  have acc (off n : Nat) (fits : off + n ≤ 440) := user.read (read.field off n fits)
  have e0 := (get 392 8 (by decide)).trans program.1
  have e1 := (get 400 8 (by decide)).trans program.2
  have e3 := (get 384 8 (by decide)).trans version
  have e4 := (get 82 1 (by decide)).trans plain
  have e5 := get 0 4 (by decide)
  have a0 := acc 392 8 (by decide)
  have a1 := acc 400 8 (by decide)
  have a3 := acc 384 8 (by decide)
  have a4 := acc 82 1 (by decide)
  have a5 := acc 0 4 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at e0 e1 e3 e4 e5 a0 a1 a3 a4 a5
  x86_block text
  simp only [zeroAdd, engine]
  simp only [BitVec.ofNat_eq_ofNat, e0, e1]
  refine ⟨a0, a1, ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  x86_block text
  simp only [zeroAdd, engine]
  simp only [BitVec.ofNat_eq_ofNat, e3]
  refine ⟨a3, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  x86_block text
  rw [ite_eq_right (by simpa using some_)]
  x86_block text
  simp only [zeroAdd, engine]
  simp only [BitVec.ofNat_eq_ofNat, e3]
  refine ⟨a3, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  x86_block text
  simp only [zeroAdd, engine]
  simp only [BitVec.ofNat_eq_ofNat, e4]
  refine ⟨a4, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block text
  simp only [zeroAdd, addZero, engine]
  simp only [e5]
  refine ⟨a5, ?_⟩
  have bit : (BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE start vm 4))).getLsbD 16 = true := by
    revert active
    generalize readLE start vm 4 = x
    intro active
    simp only [BitVec.ofNat_eq_ofNat] at active
    bv_decide
  rw [ite_eq_right (by rw [bit]; decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨⟨by change _ + _ = _; decide, run.stack, run.thread,
    run.low, run.high⟩, h.locals⟩, rfl, rfl⟩

/-- The word with 32 set bits, as the code loads it. -/
private abbrev most : Word := BitVec.zeroExtend 64 (BitVec.truncate 32 (4294967295 : Word))

/-- The tests of the code for a length of nine bytes. -/
private theorem prefix_four {x : Word}
    (one : (!decide (x.toNat < BitVec.toNat (253 : Word))) = true)
    (two : (!(decide (x.toNat < BitVec.toNat (65535 : Word)) || x == 65535)) = true)
    (three : (!(decide (x.toNat < most.toNat) || x == most)) = true) :
    prefixSize x = 9 := by
  have eq (y : Word) : (x == y) = decide (x.toNat = y.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_eq]
  simp only [eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    show most.toNat = 4294967295 by decide, show BitVec.toNat (253 : Word) = 253 by decide,
    show BitVec.toNat (65535 : Word) = 65535 by decide] at one two three
  rw [prefixSize, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The tests of the code for a length of five bytes. -/
private theorem prefix_three {x : Word}
    (one : (!decide (x.toNat < BitVec.toNat (253 : Word))) = true)
    (two : (!(decide (x.toNat < BitVec.toNat (65535 : Word)) || x == 65535)) = true)
    (three : ¬(!(decide (x.toNat < most.toNat) || x == most)) = true) :
    prefixSize x = 5 := by
  have eq (y : Word) : (x == y) = decide (x.toNat = y.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_eq]
  simp only [eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    show most.toNat = 4294967295 by decide, show BitVec.toNat (253 : Word) = 253 by decide,
    show BitVec.toNat (65535 : Word) = 65535 by decide] at one two three
  rw [prefixSize, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The tests of the code for a length of three bytes. -/
private theorem prefix_two {x : Word} (one : (!decide (x.toNat < BitVec.toNat (253 : Word))) = true)
    (two : ¬(!(decide (x.toNat < BitVec.toNat (65535 : Word)) || x == 65535)) = true) :
    prefixSize x = 3 := by
  have eq (y : Word) : (x == y) = decide (x.toNat = y.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_eq]
  simp only [eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    show BitVec.toNat (253 : Word) = 253 by decide,
    show BitVec.toNat (65535 : Word) = 65535 by decide] at one two
  rw [prefixSize, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The test of the code for a length of one byte. -/
private theorem prefix_one {x : Word}
    (one : ¬(!decide (x.toNat < BitVec.toNat (253 : Word))) = true) :
    prefixSize x = 1 := by
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not,
    show BitVec.toNat (253 : Word) = 253 by decide] at one
  rw [prefixSize, ite_eq_left one]

/-- Every witness with an item takes the function to the loop. The size of the
count has one of four forms. The sum starts with this size. -/
theorem keyItems
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 1428) sp g) l 0 s)
    (list : s.regs 3 = wit) (count : s.regs 1 = word n) (many : 0 < n ∧ n < 2 ^ 60) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Runs (verify + 2464) sp g) l 0 u ∧
        u.regs 3 = wit ∧ u.regs 8 = 0 ∧ u.regs 1 = word n ∧ u.regs 2 = prefixSize (word n) := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  have number : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat]
    omega
  have full : ¬ (word n = 0) := fun zero => by
    rw [zero] at number
    simp at number
    omega
  -- The four forms meet before the loop.
  have join {f : Flags} {q : Nat → Word} (three : q 3 = wit) (one : q 1 = word n)
      (keep : Keeps q s.regs) (two : q 2 = prefixSize (word n)) :
      CheckedArrives p ⟨verify + 1496, q, f, s.mem, s.fsBase⟩ fun u =>
        InVerify p H sp g depth I start first (Runs (verify + 2464) sp g) l 0 u ∧
          u.regs 3 = wit ∧ u.regs 8 = 0 ∧ u.regs 1 = word n ∧ u.regs 2 = prefixSize (word n) := by
    x86_block text
    exact ⟨by dsimp only; decide, _, .refl, h.goto (run.next (by change _ + _ = _; decide) keep)
      rfl, three, rfl, one, two⟩
  x86_block text
  rw [ite_eq_right (by simpa [count] using full)]
  x86_block text
  split
  · x86_block text
    split
    · x86_block text
      split
      · x86_block text 1496
        exact join list count ⟨rfl, rfl, rfl, rfl⟩
          (count ▸ (prefix_four (by assumption) (by assumption) (by assumption)).symm)
      x86_block text
      exact join list count ⟨rfl, rfl, rfl, rfl⟩
        (count ▸ (prefix_three (by assumption) (by assumption) (by assumption)).symm)
    x86_block text
    exact join list count ⟨rfl, rfl, rfl, rfl⟩
      (count ▸ (prefix_two (by assumption) (by assumption)).symm)
  x86_block text
  exact join list count ⟨rfl, rfl, rfl, rfl⟩ (count ▸ (prefix_one (by assumption)).symm)

/-- A small number is not negative as a signed word. -/
private theorem signed {k : Nat} (small : k < 2 ^ 63) : (word k).toInt = k := by
  have value : (word k).toNat = k := by
    rw [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [value]; omega), value]

/-- One round adds the size of one item and goes to the next one. -/
private theorem lengthRound {fs : Word} {f : Flags} {j : Nat}
    (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size)
    (item : UserSpan p.readable (r 3 + 8) 8) (at_ : r 8 = word j) (count : r 1 = word n)
    (less : j < n) (few : n < 2 ^ 60) :
    CheckedArrives p ⟨verify + 2464, r, f, m, fs⟩ fun t =>
      t.pc = verify + 2464 ∧ Keeps t.regs r ∧ t.regs 3 = r 3 + 24 ∧ t.regs 8 = word (j + 1) ∧
        t.regs 1 = word n ∧
        t.regs 2 = r 2 + (prefixSize (readLE m (r 3 + 8) 8) + readLE m (r 3 + 8) 8) ∧
        t.mem = m := by
  x86_block mapped
  simp only [at_, count]
  rw [ite_eq_right (by
    simp only [decide_eq_true_eq]
    rw [signed (by omega), signed (by omega)]
    omega)]
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨item, ?_⟩
  generalize readLE m (r 3 + 8) 8 = size
  have next : word j + 1 = word (j + 1) := by
    rw [word, word, BitVec.ofNat_add]
    rfl
  have leave {f' : Flags} {q : Nat → Word} (nine : q 9 = r 3) (keep : Keeps q r)
      (eight : q 8 = word j) (one : q 1 = word n) (two : q 2 = r 2) (three : q 3 = size)
      (ten : q 10 = prefixSize size) :
      CheckedArrives p ⟨verify + 2446, q, f', m, fs⟩ fun t =>
        t.pc = verify + 2464 ∧ Keeps t.regs r ∧ t.regs 3 = r 3 + 24 ∧ t.regs 8 = word (j + 1) ∧
          t.regs 1 = word n ∧ t.regs 2 = r 2 + (prefixSize size + size) ∧ t.mem = m := by
    x86_block mapped 2464
    simp only [zeroAdd]
    refine ⟨by dsimp only; decide, _, .refl, by change _ + _ = _; decide, keep,
      congrArg (· + 24) nine, (congrArg (· + 1) eight).trans next, one, ?_, rfl⟩
    dsimp only [put, reduceIte]
    simp [two, three, ten]
    ac_rfl
  split
  · x86_block mapped
    split
    · x86_block mapped
      split
      · x86_block mapped
        exact leave rfl ⟨rfl, rfl, rfl, rfl⟩ at_ count rfl rfl
          (prefix_four (by assumption) (by assumption) (by assumption)).symm
      x86_block mapped
      exact leave rfl ⟨rfl, rfl, rfl, rfl⟩ at_ count rfl rfl
        (prefix_three (by assumption) (by assumption) (by assumption)).symm
    x86_block mapped
    exact leave rfl ⟨rfl, rfl, rfl, rfl⟩ at_ count rfl rfl
      (prefix_two (by assumption) (by assumption)).symm
  x86_block mapped
  exact leave rfl ⟨rfl, rfl, rfl, rfl⟩ at_ count rfl rfl (prefix_one (by assumption)).symm

/-- Two parts of a run follow each other. -/
theorem next {P Q : State → Prop} (h : CheckedArrives p s P)
    (k : ∀ t, P t → CheckedArrives p t Q) : CheckedArrives p s Q := by
  obtain ⟨low, t, path, at_⟩ := h
  obtain ⟨-, u, path', done⟩ := k t at_
  exact ⟨low, u, path.trans path', done⟩

/-- The loop adds the size of every item. -/
theorem lengthsLoop (user : Canonical p)
    (mapped : Mapped verify btcdAMD64VerifyWitnessProgram m)
    (ex : UserSpan p.executable verify btcdAMD64VerifyWitnessProgram.size)
    (list : Span p.readable wit (24 * n)) (few : n < 2 ^ 60) :
    ∀ (left j : Nat) (r : Nat → Word) (f : Flags) (fs : Word), j + left = n →
      r 3 = wit + word (24 * j) → r 8 = word j → r 1 = word n →
      r 2 = prefixSize (word n) + itemSizes m wit j →
      CheckedArrives p ⟨verify + 2464, r, f, m, fs⟩ fun t =>
        t.pc = verify + 2540 ∧ Keeps t.regs r ∧
          t.regs 2 = prefixSize (word n) + itemSizes m wit n ∧ t.mem = m := by
  intro left
  induction left with
  | zero =>
    intro j r f fs total row at_ count sum
    obtain rfl : j = n := by omega
    x86_block mapped
    simp only [at_, count]
    rw [ite_eq_left (by simp)]
    exact ⟨by dsimp only; decide, _, .refl, by change _ + _ = _; decide, ⟨rfl, rfl, rfl, rfl⟩,
      sum, rfl⟩
  | succ left ih =>
    intro j r f fs total row at_ count sum
    have item : UserSpan p.readable (r 3 + 8) 8 := by
      rw [row]
      have h := user.read ((list.field (24 * j) 24 (by omega)).field 8 8 (by decide))
      exact h
    refine next (lengthRound mapped ex item at_ count (by omega) few) ?_
    rintro ⟨pc, q, f', m', fs'⟩ ⟨at1, keep, three, eight, one, two, mem⟩
    dsimp only at at1 keep three eight one two mem
    subst pc m'
    have row' : q 3 = wit + word (24 * (j + 1)) := by
      rw [three, row, word, word, show 24 * (j + 1) = 24 * j + 24 by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc]
      rfl
    rw [sum, row, BitVec.add_assoc] at two
    obtain ⟨low, u, path, at2, keep', sum', mem⟩ :=
      ih (j + 1) q f' fs' (by omega) row' eight one two
    exact ⟨low, u, path, at2, keep.trans keep', sum', mem⟩

/-- The store of four bytes keeps the low half of a word. -/
private theorem low_half (x : Word) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 4294967295 = x &&& 0xffffffff := by
  bv_decide

/-- The function saves the budget and asks for the Taproot data of the engine. -/
theorem keyObject (user : Canonical p)
    (code : Linked p I start (verify, btcdAMD64VerifyWitnessProgram))
    (h : InVerify p H sp g depth I start first (Runs (verify + 2540) sp g) l 0 s)
    (avoid : Avoid l [(140, 4)] 424) (deep : 8 ≤ depth) :
    CheckedArrives p s fun u =>
      InVerify p H sp g depth I start first (Calls btcdAMD64NewObjectBase (verify + 2565) sp g)
        ((140, 4, (s.regs 2 + 50) &&& 0xffffffff) :: l) 0 u ∧
        u.regs 0 = GoType.context.base := by
  have run := h.run
  refine from_pc run.pc ?_
  have text := code.now h.locals.frame
  have ex := code.1
  dsimp only at text ex
  x86_block text
  simp only [zeroAdd, run.stack]
  refine Taproot.put user h.locals code 140 4 avoid (by decide)
    (fun _ => slot_four _ _ _) fun m0 seat text => ?_
  x86_block text
  simp only [run.stack]
  rw [low_half] at seat
  exact ⟨Taproot.below user seat.frame deep, by dsimp only; decide, _, .refl,
    ⟨.of (m := m0) ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩ (by decide), by exact seat.called deep⟩,
    by change _ + _ = _; decide⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
