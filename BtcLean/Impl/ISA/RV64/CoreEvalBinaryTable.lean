import BtcLean.Impl.ISA.RV64.CoreEvalUnaryTable

/-!
  # The thirteen binary operations on RV64

  NUMEQUAL and NUMEQUALVERIFY share their code. The handler makes the
  difference after the push.

  Checked claims:
  * `binaryCompute`: x25 holds the result of the reference.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 65536

private def sameRaw := isa_region coreRV64EvalScript 6780 12
private def mainRaw := isa_region coreRV64EvalScript 7060 166

private def sameCode := sameRaw.val
private def mainCode := mainRaw.val

private def sameSlice : Slice := ⟨6780, sameCode, by decide +kernel, _, by decide +kernel,
  sameRaw.property⟩
private def mainSlice : Slice := ⟨7060, mainCode, by decide +kernel, _, by decide +kernel,
  mainRaw.property⟩

variable {p : Permissions} {m : Memory} {sp : Word} {r : Nat → Word} {op : Nat} {a b : Int}

/-- The operation of the binary opcode with the byte `op`. The lower operand
is `a`. -/
def binaryValue (op : Nat) (a b : Int) : Int :=
  if op = 0x93 then a + b else if op = 0x94 then a - b
  else if op = 0x9a then boolNumber (a ≠ 0 ∧ b ≠ 0)
  else if op = 0x9b then boolNumber (a ≠ 0 ∨ b ≠ 0)
  else if op = 0x9c ∨ op = 0x9d then boolNumber (a = b)
  else if op = 0x9e then boolNumber (a ≠ b) else if op = 0x9f then boolNumber (a < b)
  else if op = 0xa0 then boolNumber (b < a) else if op = 0xa1 then boolNumber (a ≤ b)
  else if op = 0xa2 then boolNumber (b ≤ a) else if op = 0xa3 then min a b else max a b

/-- The result is in x25. -/
def Decided (r : Nat → Word) (m : Memory) (x : Word) (t : State) : Prop :=
  t.pc = evalEntry + 6792 ∧ (∀ j ∈ 20 :: evalKept, t.regs j = r j) ∧ t.regs 25 = x ∧ t.mem = m

/-- What the operations need: both operands and the constant zero. -/
private structure Pair (p : Permissions) (sp : Word) (m : Memory) (r : Nat → Word) (a b : Int) :
    Prop where
  linked : Linked p m
  room : Room p 65776 1744 0 sp
  zero : readLE m coreRV64NumberZero 8 = 0
  zeroRead : DataAccess p.readable coreRV64NumberZero 8
  top : r 2 = sp
  lower : readLE m (sp + 248#64) 8 = BitVec.ofInt 64 a
  upper : readLE m (sp + 256#64) 8 = BitVec.ofInt 64 b
  smallA : a.natAbs < 2 ^ 31
  smallB : b.natAbs < 2 ^ 31

/-- The code of one operation. -/
private abbrev Runs (at_ : Nat) (value : Int → Int → Int) : Prop :=
  ∀ {p : Permissions} {m : Memory} {sp : Word} {r : Nat → Word} {a b : Int},
    Pair p sp m r a b → CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 at_, r, m⟩
      (Decided r m (BitVec.ofInt 64 (value a b)))

/-- The bit of a comparison is the number of the reference. -/
private theorem chosen {c q : Prop} [Decidable c] [Decidable q] (same : c ↔ q) :
    (if c then 1#64 else 0#64) = BitVec.ofInt 64 (boolNumber q) := by
  unfold boolNumber
  by_cases yes : q <;> simp [yes, same]

/-- Two operands are equal exactly if the difference of their words is zero. -/
private theorem operand_eq (smallA : a.natAbs < 2 ^ 31) (smallB : b.natAbs < 2 ^ 31) :
    (BitVec.ofInt 64 a + -BitVec.ofInt 64 b).toNat = 0 ↔ a = b := by
  refine ⟨fun null => ?_, fun same => same ▸ by rw [BitVec.add_right_neg]; rfl⟩
  have same : BitVec.ofInt 64 a = BitVec.ofInt 64 b := by
    generalize BitVec.ofInt 64 a = x, BitVec.ofInt 64 b = y at null
    bv_omega
  have := congrArg BitVec.toInt same
  rwa [operand_toInt (by omega), operand_toInt (by omega)] at this

/-- The two forms of a negated comparison. -/
private theorem flipped {c : Prop} [Decidable c] :
    ((if c then 1#64 else 0#64) ^^^ 1#64) <<< 32 >>> 32 = if ¬c then 1#64 else 0#64 := by
  by_cases yes : c <;> simp [yes]

/-- The address of the constant zero relative to the code. -/
private theorem zeroPlace : mainSlice.base + 7103980#64 = coreRV64NumberZero := by decide

private theorem runAdd : Runs 7060 (· + ·) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  refine enterSlice mainSlice mainCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, lower, upper]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
    (BitVec.ofInt_add ..).symm, rfl⟩

private theorem runSub : Runs 7216 (· - ·) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  refine enterSlice mainSlice mainCode 156 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, lower, upper]
  refine ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], ?_, rfl⟩
  change _ = BitVec.ofInt 64 (a - b)
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
  rfl

private theorem runEqual : Runs 6780 (fun a b => boolNumber (a = b)) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  refine enterSlice sameSlice sameCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, lower, upper] 12
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
    chosen (Nat.lt_one_iff.trans (operand_eq smallA smallB)), rfl⟩

private theorem runDiffer : Runs 7182 (fun a b => boolNumber (a ≠ b)) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  refine enterSlice mainSlice mainCode 122 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, lower, upper]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
    chosen (Nat.pos_iff_ne_zero.trans (operand_eq smallA smallB).not), rfl⟩

private theorem runLess : Runs 7172 (fun a b => boolNumber (a < b)) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  refine enterSlice mainSlice mainCode 112 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, lower, upper]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
    chosen (by rw [operand_toInt (by omega), operand_toInt (by omega)]), rfl⟩

private theorem runGreater : Runs 7162 (fun a b => boolNumber (b < a)) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  refine enterSlice mainSlice mainCode 102 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, lower, upper]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
    chosen (by rw [operand_toInt (by omega), operand_toInt (by omega)]), rfl⟩

private theorem runUpTo : Runs 7142 (fun a b => boolNumber (a ≤ b)) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  refine enterSlice mainSlice mainCode 82 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, lower, upper]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
    flipped.trans (chosen (by
      rw [operand_toInt (by omega), operand_toInt (by omega), not_lt])), rfl⟩

private theorem runDownTo : Runs 7122 (fun a b => boolNumber (b ≤ a)) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  refine enterSlice mainSlice mainCode 62 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, lower, upper]
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
    flipped.trans (chosen (by
      rw [operand_toInt (by omega), operand_toInt (by omega), not_lt])), rfl⟩

/-- The test of an operand for zero. -/
private theorem null_test (small : a.natAbs < 2 ^ 31) :
    (BitVec.ofInt 64 a == 0#64) = decide (a = 0) := operand_zero (by omega)

/-- The same as a test of the bits. -/
private theorem positive (small : a.natAbs < 2 ^ 31) : 0 < (BitVec.ofInt 64 a).toNat ↔ a ≠ 0 := by
  have test := null_test small
  rw [Nat.pos_iff_ne_zero, ne_eq, ne_eq, ← decide_eq_true_iff (p := a = 0), ← test, beq_iff_eq,
    ← BitVec.toNat_inj]
  rfl

private theorem runEither : Runs 7080 (fun a b => boolNumber (a ≠ 0 ∨ b ≠ 0)) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  have test := null_test smallA
  refine enterSlice mainSlice mainCode 20 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0
  · rw [none] at lower
    rv_steps 2 code ex room [top, lower, upper, zeroPlace, zero, bne, beq_self_eq_true]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
      chosen ((positive smallB).trans (by simp [none])), rfl⟩
  · rw [decide_eq_false none] at test
    rv_steps 1 code ex room [top, lower, upper, zeroPlace, zero, bne, test]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
      by simp [none, boolNumber, put_apply], rfl⟩

private theorem runBoth : Runs 7196 (fun a b => boolNumber (a ≠ 0 ∧ b ≠ 0)) := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  have test := null_test smallA
  refine enterSlice mainSlice mainCode 136 linked rfl (by decide) fun code ex => ?_
  by_cases none : a = 0
  · rw [none] at lower
    rv_steps 2 code ex room [top, lower, upper, zeroPlace, zero, bne, beq_self_eq_true]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
      by simp [none, boolNumber, put_apply], rfl⟩
  · rw [decide_eq_false none] at test
    rv_steps 2 code ex room [top, lower, upper, zeroPlace, zero, bne, test]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
      chosen ((positive smallB).trans (by simp [none])), rfl⟩

private theorem runMin : Runs 7110 min := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  have valueA := operand_toInt (v := a) (by omega)
  have valueB := operand_toInt (v := b) (by omega)
  refine enterSlice mainSlice mainCode 50 linked rfl (by decide) fun code ex => ?_
  by_cases less : a ≤ b
  · rv_steps 1 code ex room [top, lower, upper, valueA, valueB, decide_eq_true less]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
      by rw [min_eq_left less]; rfl, rfl⟩
  · rv_steps 2 code ex room [top, lower, upper, valueA, valueB, decide_eq_false less]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
      by rw [min_eq_right (not_le.mp less).le]; rfl, rfl⟩

private theorem runMax : Runs 7068 max := by
  intro p m sp r a b ⟨linked, room, zero, zeroRead, top, lower, upper, smallA, smallB⟩
  have valueA := operand_toInt (v := a) (by omega)
  have valueB := operand_toInt (v := b) (by omega)
  refine enterSlice mainSlice mainCode 8 linked rfl (by decide) fun code ex => ?_
  by_cases less : b ≤ a
  · rv_steps 1 code ex room [top, lower, upper, valueA, valueB, decide_eq_true less]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
      by rw [max_eq_left less]; rfl, rfl⟩
  · rv_steps 2 code ex room [top, lower, upper, valueA, valueB, decide_eq_false less]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], 
      by rw [max_eq_right (not_le.mp less).le]; rfl, rfl⟩

/-- The handler selects the operation and leaves its result in x25. -/
theorem binaryCompute (linked : Linked p m) (room : Room p 65776 1744 0 sp) {S : Word × Nat}
    {base : Memory} {H : Heap (Data p)} (numeric : Numeric p H S base)
    {mine : List (Word × Nat)} {k : Nat} (work : HeapWork H S base m mine k)
    (top : r 2 = sp) (code : readLE m (sp + 204#64) 4 = word op)
    (lower : readLE m (sp + 248#64) 8 = BitVec.ofInt 64 a)
    (upper : readLE m (sp + 256#64) 8 = BitVec.ofInt 64 b) (smallA : a.natAbs < 2 ^ 31)
    (smallB : b.natAbs < 2 ^ 31)
    (is : op ∈ [0x93, 0x94, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4]) :
    CheckedArrives p ⟨evalEntry + 6740, r, m⟩
      (Decided r m (BitVec.ofInt 64 (binaryValue op a b))) := by
  have range : 0x93 ≤ op ∧ op ≤ 0xa4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    omega
  obtain ⟨⟨pc, q, m'⟩, path, pcE, kept, same⟩ := binaryJump linked room (numeric.dispatch work)
    numeric.tableRead top code range.1 range.2
  dsimp only at pcE kept same
  subst pcE same
  have ready : Pair p sp m' q a b := ⟨linked, room, numeric.zero.now work, numeric.zero.read,
    (kept 2 (by decide) (by decide) (by decide)).trans top, lower, upper, smallA, smallB⟩
  have run : CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 (binaryPlace op), q, m'⟩
      (Decided q m' (BitVec.ofInt 64 (binaryValue op a b))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact runAdd ready
    · exact runSub ready
    · exact runBoth ready
    · exact runEither ready
    · exact runEqual ready
    · exact runEqual ready
    · exact runDiffer ready
    · exact runLess ready
    · exact runGreater ready
    · exact runUpTo ready
    · exact runDownTo ready
    · exact runMin ready
    · exact runMax ready
  obtain ⟨t, path2, pcT, kept2, value, memT⟩ := run
  refine ⟨t, path.trans path2, pcT, fun j mem => (kept2 j mem).trans ?_, value, memT⟩
  have : j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by
    revert j
    decide
  exact kept j this.1 this.2.1 this.2.2

end BtcLean.Impl.ISA.RV64.CoreEval
