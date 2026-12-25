import BtcLean.Impl.ISA.RV64.HandlerBox
import BtcLean.Impl.ISA.RV64.LoopStepCode

/-!
  # The code of btcd's CheckErrorCondition on RV64

  After the last script CheckErrorCondition looks at the main stack. The rules
  for a witness program ask for exactly one item, and the other rules ask for at
  least one. PopBool then takes the top item off the stack.

  Checked claims:
  * Each block does what this module says.
-/

namespace BtcLean.Impl.ISA.RV64.FinalCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm ra final : Word} {n i k : Nat}
  {clean : Bool}

set_option hygiene false in
/-- Decode a stretch of CheckErrorCondition. The numbers are its start and its
length. -/
macro "check_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64CheckErrorCondition $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped $len))

/-- What the engine says about the final stack. The flag `clean` asks for exactly
one item. A witness program of a later version does not ask for it. In a spend by the key
path of Taproot the function returns before it looks at the stack, so that case is not
here. -/
def Rules (p : Permissions) (vm final : Word) (m : Memory) : Bool → Prop
  | false => (final = 0 ∨ final = 1) ∧ readLE m vm 4 &&& 32 = 0 ∧
      readLE m (vm + 424) 8 = 0 ∧
        (final = 0 ∨ readLE m (vm + 392) 8 = 0 ∨ readLE m (vm + 384) 8 ≠ 0)
  | true => final = 1 ∧ readLE m vm 4 &&& 32 = 0 ∧ readLE m (vm + 392) 8 ≠ 0 ∧
      ((readLE m (vm + 424) 8 = 0 ∧ readLE m (vm + 384) 8 = 0) ∨
        (readLE m (vm + 424) 8 ≠ 0 ∧ readLE m (vm + 384) 8 ≠ 0 ∧
          DataAccess p.readable (readLE m (vm + 424) 8 + 64) 1 ∧
          readLE m (readLE m (vm + 424) 8 + 64) 1 = 0))

/-- The function opens its frame. -/
theorem opened (image : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (run : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (stack : r 2 = sp + 48) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 48).toNat)
    (write : Span p.writable sp 48) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckErrorConditionBase + 36 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1)]) := by
  rw [show btcdRV64CheckErrorConditionBase = btcdRV64CheckErrorConditionBase + BitVec.ofNat 64 0
    from rfl]
  check_piece 0 36
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl⟩

/-- The number of items allows a look at the top one. -/
theorem allows (image : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (run : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (self : r 10 = vm) (last : r 11 = final) (read : Span p.readable vm 440)
    (lined : vm.toNat % 8 = 0) (index : readLE m (vm + 152) 8 = word i)
    (count : readLE m (vm + 136) 8 = word k) (small : i < 2 ^ 63) (done : k ≤ i)
    (depth : readLE m (vm + 296) 8 = word n) (few : n < 2 ^ 31) (rules : Rules p vm final m clean)
    (one : clean = true → n = 1) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 36, r, m⟩ fun t =>
      t.pc = btcdRV64CheckErrorConditionBase + 264 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = vm ∧ t.mem = m := by
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (vm + o) 8 := Spend.rvSlot read lined fits (by decide) even
  have flags : DataAccess p.readable vm 4 :=
    ⟨by have := vm.isLt; omega, by simpa using read.field 0 4 (by decide)⟩
  check_piece 36 228
  simp only [self]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  have over : ¬(word i).toInt < (word k).toInt := by
    rw [Loop.Checks.signed (by omega), Loop.Checks.signed (by omega)]
    omega
  have three : readLE m vm 4 &&& 32 = 0 := by
    cases clean
    · exact rules.2.1
    · exact rules.2.1
  cases clean with
  | false =>
    obtain ⟨which, _, tap, mode⟩ := rules
    rw [tap, ite_eq_left (by decide)]
    rv_block mapped 228
    simp only [self, index, count]
    refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
    rw [ite_eq_right (by simpa using over)]
    rv_block mapped 228
    simp only [last]
    rcases mode with zero | none
    · rw [zero, ite_eq_left (by decide)]
      rv_block mapped 228
      simp only [self]
      refine ⟨flags, ?_⟩
      rw [three, ite_eq_right (by decide)]
      subst eq
      exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩
    rcases which with zero | one
    · rw [zero, ite_eq_left (by decide)]
      rv_block mapped 228
      simp only [self]
      refine ⟨flags, ?_⟩
      rw [three, ite_eq_right (by decide)]
      subst eq
      exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩
    rw [one, ite_eq_right (by decide)]
    rv_block mapped 228
    simp only [self]
    refine ⟨slot _ (by decide) (by decide), ?_⟩
    by_cases empty : readLE m (vm + 392) 8 = 0
    · rw [empty, ite_eq_left (by decide)]
      rv_block mapped 228
      simp only [self]
      refine ⟨flags, ?_⟩
      rw [three, ite_eq_right (by decide)]
      rv_block mapped 228
      subst eq
      exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩
    · rw [ite_eq_right (by simpa using empty)]
      rv_block mapped 228
      simp only [self]
      refine ⟨slot _ (by decide) (by decide), ?_⟩
      rw [ite_eq_left (by simpa using none.resolve_left empty)]
      rv_block mapped 228
      simp only [self]
      refine ⟨flags, ?_⟩
      rw [three, ite_eq_right (by decide)]
      rv_block mapped 228
      subst eq
      exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩
  | true =>
    obtain ⟨rfl, _, some, which⟩ := rules
    obtain rfl := one rfl
    rcases which with ⟨tap, version⟩ | ⟨tap, version, access, must⟩
    · rw [tap, ite_eq_left (by decide)]
      rv_block mapped 228
      simp only [self, index, count]
      refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
      rw [ite_eq_right (by simpa using over)]
      rv_block mapped 228
      simp only [last]
      rw [ite_eq_right (by decide)]
      rv_block mapped 228
      simp only [self]
      refine ⟨slot _ (by decide) (by decide), ?_⟩
      rw [ite_eq_right (by simpa using some)]
      rv_block mapped 228
      simp only [self, version]
      refine ⟨slot _ (by decide) (by decide), ?_⟩
      rw [ite_eq_right (by decide)]
      rv_block mapped 228
      simp only [self, depth]
      refine ⟨slot _ (by decide) (by decide), ?_⟩
      rw [ite_eq_left (by decide)]
      rv_block mapped 228
      simp only [self]
      refine ⟨flags, ?_⟩
      rw [three, ite_eq_right (by decide)]
      rv_block mapped 228
      subst eq
      exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩
    · rw [ite_eq_right (by simpa using tap)]
      rv_block mapped 228
      refine ⟨access, ?_⟩
      rw [must, ite_eq_left (by decide)]
      rv_block mapped 228
      simp only [self, index, count]
      refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
      rw [ite_eq_right (by simpa using over)]
      rv_block mapped 228
      simp only [last]
      rw [ite_eq_right (by decide)]
      rv_block mapped 228
      simp only [self]
      refine ⟨slot _ (by decide) (by decide), ?_⟩
      rw [ite_eq_right (by simpa using some)]
      rv_block mapped 228
      simp only [self]
      refine ⟨slot _ (by decide) (by decide), ?_⟩
      rw [ite_eq_left (by simpa using version)]
      rv_block mapped 228
      simp only [self]
      refine ⟨flags, ?_⟩
      rw [ite_eq_left (by
        change 0 < _
        exact Nat.pos_of_ne_zero fun zero => tap (BitVec.eq_of_toNat_eq zero)), three,
        ite_eq_right (by decide)]
      rv_block mapped 228
      rv_block mapped 228
      simp only [self, depth]
      refine ⟨slot _ (by decide) (by decide), ?_⟩
      rw [ite_eq_left (by decide)]
      subst eq
      exact ⟨_, .refl, rfl, rfl, rfl, self, rfl⟩

/-- From offset `off` the function stores an error value and calls the
conversion, which returns to offset `next`. -/
def Fills (off next : Nat) (cond : (Nat → Word) → Memory → Permissions → Prop) : Prop :=
  ∀ (p : Permissions) (r : Nat → Word) (m : Memory) (f : Word),
    Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m →
    TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size → r 2 = f →
    Span p.writable f 48 → f.toNat % 8 = 0 → cond r m p →
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + word off, r, m⟩ fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧
        t.regs 1 = btcdRV64CheckErrorConditionBase + word next ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ScriptErrorTypeBase ∧ t.regs 11 = f + word 24 ∧
        ∃ a b c, t.mem = puts m f [(24, 8, a), (32, 8, b), (40, 8, c)]

/-- What the function finds before it counts the items under the strict rules. -/
def Crowds (n : Nat) (r : Nat → Word) (m : Memory) (p : Permissions) : Prop :=
  r 11 = 1 ∧ Span p.readable (r 10) 440 ∧ (r 10).toNat % 8 = 0 ∧
    (∃ i k, readLE m (r 10 + 152) 8 = word i ∧ readLE m (r 10 + 136) 8 = word k ∧ i < 2 ^ 63 ∧
      k ≤ i) ∧ readLE m (r 10 + 392) 8 ≠ 0 ∧ readLE m (r 10 + 296) 8 = word n ∧ n < 2 ^ 31 ∧ n ≠ 1

/-- A number of items that is not one. -/
theorem not_one (few : n < 2 ^ 31) (ne : n ≠ 1) : ((1 : Word) == word n) = false := by
  rw [beq_eq_false_iff_ne]
  intro eq
  have := congrArg BitVec.toNat eq
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  exact ne this.symm

/-- After a witness program of version zero, another number than one is an error. -/
theorem crowded_old : Fills 36 148 fun r m p => Crowds n r m p ∧
    readLE m (r 10 + 424) 8 = 0 ∧ readLE m (r 10 + 384) 8 = 0 := by
  intro p r m f image run stack write align ⟨⟨last, read, lined, ⟨i, k, index, count, small, done⟩,
    prog, depth, few, ne⟩, tap, version⟩
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (r 10 + o) 8 := Spend.rvSlot read lined fits (by decide) even
  have over : ¬(word i).toInt < (word k).toInt := by
    rw [Loop.Checks.signed (by omega), Loop.Checks.signed (by omega)]
    omega
  check_piece 36 112
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [tap, ite_eq_left (by decide)]
  rv_block mapped 112
  simp only [index, count]
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using over)]
  rv_block mapped 112
  simp only [last]
  rw [ite_eq_right (by decide)]
  rv_block mapped 112
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using prog)]
  rv_block mapped 112
  simp only [version]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped 112
  simp only [depth]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [Loop.Stepping.narrow few, not_one few ne, ite_eq_right (by decide)]
  rv_block mapped 112
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩

/-- After a script of the script path of Taproot it is an error too. -/
theorem crowded_tap : Fills 36 246 fun r m p => Crowds n r m p ∧
    readLE m (r 10) 4 &&& 32 = 0 ∧
    readLE m (r 10 + 424) 8 ≠ 0 ∧ readLE m (r 10 + 384) 8 ≠ 0 ∧
      DataAccess p.readable (readLE m (r 10 + 424) 8 + 64) 1 ∧
      readLE m (readLE m (r 10 + 424) 8 + 64) 1 = 0 := by
  intro p r m f image run stack write align ⟨⟨last, read, lined, ⟨i, k, index, count, small, done⟩,
    prog, depth, few, ne⟩, three, tap, version, access, must⟩
  have slot (o : Word) (fits : o.toNat + 8 ≤ 440) (even : o.toNat % 8 = 0) :
      DataAccess p.readable (r 10 + o) 8 := Spend.rvSlot read lined fits (by decide) even
  have flags : DataAccess p.readable (r 10) 4 :=
    ⟨by have := (r 10).isLt; omega, by simpa using read.field 0 4 (by decide)⟩
  have over : ¬(word i).toInt < (word k).toInt := by
    rw [Loop.Checks.signed (by omega), Loop.Checks.signed (by omega)]
    omega
  check_piece 36 210
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using tap)]
  rv_block mapped 210
  refine ⟨access, ?_⟩
  rw [must, ite_eq_left (by decide)]
  rv_block mapped 210
  simp only [index, count]
  refine ⟨slot _ (by decide) (by decide), slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using over)]
  rv_block mapped 210
  simp only [last]
  rw [ite_eq_right (by decide)]
  rv_block mapped 210
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using prog)]
  rv_block mapped 210
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by simpa using version)]
  rv_block mapped 210
  refine ⟨flags, ?_⟩
  rw [ite_eq_left (by
    change 0 < _
    exact Nat.pos_of_ne_zero fun zero => tap (BitVec.eq_of_toNat_eq zero)), three,
    ite_eq_right (by decide)]
  rv_block mapped 210
  rv_block mapped 210
  simp only [depth]
  refine ⟨slot _ (by decide) (by decide), ?_⟩
  rw [Loop.Stepping.narrow few, not_one few ne, ite_eq_right (by decide)]
  rv_block mapped 210
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩

/-- An empty stack is an error. -/
theorem empty : Fills 264 404 fun r m p =>
    readLE m (r 10 + 296) 8 = 0 ∧ DataAccess p.readable (r 10 + 296) 8 := by
  intro p r m f image run stack write align ⟨zero, access⟩
  check_piece 264 140
  refine ⟨access, ?_⟩
  rw [zero, ite_eq_left (by decide)]
  rv_block mapped 140
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩

/-- PopBool takes the top item. -/
theorem asks (image : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (run : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (self : r 10 = vm) (access : DataAccess p.readable (vm + 296) 8)
    (depth : readLE m (vm + 296) 8 = word n) (few : n < 2 ^ 31) (some : n ≠ 0) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 264, r, m⟩ fun t =>
      t.pc = btcdRV64PopBoolBase ∧ t.regs 1 = btcdRV64CheckErrorConditionBase + 282 ∧
        t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m := by
  check_piece 264 18
  simp only [self, depth]
  refine ⟨access, ?_⟩
  rw [Loop.Stepping.narrow few, ite_eq_right (by
    rw [decide_eq_true_eq, Loop.Checks.signed (by omega)]
    change ¬(n : Int) ≤ 0
    omega)]
  rv_block mapped 18
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, by rw [← self]; rfl, rfl⟩

/-- A false value is an error. -/
theorem refuses : Fills 282 340 fun r _ _ => r 11 = 0 ∧ r 10 = 0 := by
  intro p r m f image run stack write align ⟨fine, no⟩
  check_piece 282 58
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped 58
  rw [no, ite_eq_left (by decide)]
  rv_block mapped 58
  frame_run mapped ex run write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩

/-- A true value ends the check without an error. -/
theorem accepts (image : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (run : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8)
    (fine : r 11 = 0) (yes : r 10 = 1) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 282, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
        t.regs 11 = 0 ∧ t.mem = m := by
  check_piece 282 24
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped 24
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped 24
  rw [stack, link]
  exact ⟨read, rfl, rfl, trivial⟩

/-- After the conversion the function returns the error. -/
theorem fails {off : Nat} (one : off = 148 ∨ off = 246 ∨ off = 340 ∨ off = 404)
    (image : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (run : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + word off, r, m⟩ fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.mem = m := by
  rcases one with rfl | rfl | rfl | rfl
  · check_piece 148 18
    rw [stack, link]
    subst eq
    exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩
  · check_piece 246 18
    rw [stack, link]
    subst eq
    exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩
  · check_piece 340 18
    rw [stack, link]
    subst eq
    exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩
  · check_piece 404 18
    rw [stack, link]
    subst eq
    exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.FinalCheck
