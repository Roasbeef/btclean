import BtcLean.Impl.ISA.RV64.CoreEvalNumberTable
import BtcLean.Impl.ISA.RV64.CoreEvalNumeric

/-!
  # The six unary operations on RV64

  The code guards 1ADD, 1SUB, NEGATE and ABS against signed overflow. An
  operand of four bytes never gets there.

  Checked claims:
  * `unaryCompute`: the slot of the operand holds the result of the
    reference.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 65536

private def mainRaw := isa_region coreRV64EvalScript 5230 318
private def farRaw := isa_region coreRV64EvalScript 12438 50

private def mainCode := mainRaw.val
private def farCode := farRaw.val

private def mainSlice : Slice := ⟨5230, mainCode, by decide +kernel, _, by decide +kernel,
  mainRaw.property⟩
private def farSlice : Slice := ⟨12438, farCode, by decide +kernel, _, by decide +kernel,
  farRaw.property⟩

variable {p : Permissions} {m : Memory} {sp : Word} {r : Nat → Word} {op : Nat} {v : Int}

/-- The operation of the unary opcode with the byte `op`. -/
def unaryValue (op : Nat) (v : Int) : Int :=
  if op = 0x8b then v + 1 else if op = 0x8c then v - 1 else if op = 0x8f then -v
  else if op = 0x90 then |v| else if op = 0x91 then boolNumber (v = 0) else boolNumber (v ≠ 0)

/-- The result is in the slot of the operand. -/
def Computed (sp : Word) (r : Nat → Word) (m : Memory) (x : Word) (t : State) : Prop :=
  t.pc = evalEntry + 5250 ∧ (∀ j ∈ evalKept, t.regs j = r j) ∧
    Changes (spots sp [(240#64, 8)]) m t.mem ∧ readLE t.mem (sp + 240#64) 8 = x

/-- What the operations need: the operand and the two constants. -/
private structure Ready (p : Permissions) (sp : Word) (m : Memory) (r : Nat → Word) (v : Int) :
    Prop where
  linked : Linked p m
  room : Room p 65776 1744 0 sp
  one : readLE m coreRV64NumberOne 8 = 1
  oneRead : DataAccess p.readable coreRV64NumberOne 8
  zero : readLE m coreRV64NumberZero 8 = 0
  zeroRead : DataAccess p.readable coreRV64NumberZero 8
  top : r 2 = sp
  operand : readLE m (sp + 240#64) 8 = BitVec.ofInt 64 v
  small : v.natAbs < 2 ^ 31

/-- The signed value of an operand. -/
theorem operand_toInt {v : Int} (small : v.natAbs < 2 ^ 32) : (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The addresses of the constants relative to the code. -/
private theorem constants : mainSlice.base + 7105826#64 = coreRV64NumberOne ∧
    mainSlice.base + 7105810#64 = coreRV64NumberZero := by decide

/-- The smallest number, as the code computes it. -/
private theorem least : (18446744073709551615#64 : Word) <<< 63 = 9223372036854775808#64 := by
  decide

/-- The largest one. -/
private theorem largest : (18446744073709551615#64 : Word) >>> 1 = 9223372036854775807#64 := by
  decide

/-- An operand is not the smallest number. -/
private theorem not_least (small : v.natAbs < 2 ^ 31) :
    (BitVec.ofInt 64 v == 9223372036854775808#64) = false := by
  refine beq_false_of_ne fun same => ?_
  have := congrArg BitVec.toInt same
  rw [operand_toInt (by omega)] at this
  simp only [BitVec.reduceToInt] at this
  omega

/-- The comparison with zero. -/
theorem operand_zero (small : v.natAbs < 2 ^ 32) :
    (BitVec.ofInt 64 v == 0#64) = decide (v = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  refine ⟨fun same => ?_, fun same => same ▸ rfl⟩
  have := congrArg BitVec.toInt same
  rwa [operand_toInt small, BitVec.toInt_zero] at this

private theorem runAdd (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 5356, r, m⟩
    (Computed sp r m (BitVec.ofInt 64 (v + 1))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, operand, small⟩ := h
  have whole := linked
  have test : decide ((9223372036854775806#64).toInt < (BitVec.ofInt 64 v).toInt) = false := by
    rw [operand_toInt (by omega)]
    exact decide_eq_false (by simp only [BitVec.reduceToInt]; omega)
  refine enterSlice mainSlice mainCode 126 linked rfl (by decide) fun code ex => ?_
  rv_steps 4 code ex room [top, operand, constants.1, one, bne, largest,
    show ((1#64 : Word) == 0#64) = false by decide,
    show decide ((0#64 : Word).toInt < (1#64 : Word).toInt) = true by decide,
    show (9223372036854775807#64 + 18446744073709551615#64 : Word) = 9223372036854775806#64 by
      decide, test]
  refine enterSlice farSlice farCode 12 whole rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top]
  refine ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], by rv_spots,
    (X86.StackReads.eight _ _ _).trans ?_⟩
  rw [BitVec.ofInt_add, BitVec.add_comm]
  rfl

private theorem runSub (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 5454, r, m⟩
    (Computed sp r m (BitVec.ofInt 64 (v - 1))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, operand, small⟩ := h
  have whole := linked
  have test : decide ((BitVec.ofInt 64 v).toInt < (9223372036854775809#64).toInt) = false := by
    rw [operand_toInt (by omega)]
    exact decide_eq_false (by simp only [BitVec.reduceToInt]; omega)
  refine enterSlice mainSlice mainCode 224 linked rfl (by decide) fun code ex => ?_
  rv_steps 4 code ex room [top, operand, constants.1, one, bne, least,
    show ((1#64 : Word) == 0#64) = false by decide,
    show decide ((0#64 : Word).toInt < (1#64 : Word).toInt) = true by decide,
    show (9223372036854775808#64 + 1#64 : Word) = 9223372036854775809#64 by decide, test]
  refine enterSlice farSlice farCode 32 whole rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top]
  refine ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], by rv_spots,
    (X86.StackReads.eight _ _ _).trans ?_⟩
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add]
  rfl

/-- The negation of an operand. -/
private theorem runMinus (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (at_ : r 15 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 31) :
    CheckedArrives p ⟨evalEntry + 5434, r, m⟩ (Computed sp r m (BitVec.ofInt 64 (-v))) := by
  refine enterSlice mainSlice mainCode 204 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, at_, least, not_least small, bne] 20
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], by rv_spots,
    (X86.StackReads.eight _ _ _).trans BitVec.ofInt_neg.symm⟩

private theorem runNegate (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 5432, r, m⟩
    (Computed sp r m (BitVec.ofInt 64 (-v))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, operand, small⟩ := h
  refine enterSlice mainSlice mainCode 202 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [top, operand, least, not_least small, bne] 20
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], by rv_spots,
    (X86.StackReads.eight _ _ _).trans BitVec.ofInt_neg.symm⟩

private theorem runAbs (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 5530, r, m⟩
    (Computed sp r m (BitVec.ofInt 64 |v|)) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, operand, small⟩ := h
  have whole := linked
  have value : (BitVec.ofInt 64 v).toInt = v := operand_toInt (by omega)
  refine enterSlice mainSlice mainCode 300 linked rfl (by decide) fun code ex => ?_
  by_cases pos : 0 ≤ v
  · rv_steps 1 code ex room [top, operand, constants.2, zero, value, BitVec.toInt_zero,
      decide_eq_true pos]
    rw [abs_of_nonneg pos]
    exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], .refl, operand⟩
  · rv_steps 2 code ex room [top, operand, constants.2, zero, value, BitVec.toInt_zero,
      decide_eq_false pos] 204
    rw [abs_of_neg (by omega)]
    obtain ⟨t, path, pc, kept, keep, value⟩ := runMinus (r := put (put (put (put (put r 14
      (mainSlice.base + 7106860#64)) 14 (mainSlice.base + 7105618#64)) 15 (BitVec.ofInt 64 v))
        14 0#64) 0 (mainSlice.base + 318#64)) whole room top rfl small
    refine ⟨t, path, pc, fun j mem => (kept j mem).trans ?_, keep, value⟩
    revert j
    simp [evalKept, put_apply]

/-- The tests of the code for zero. -/
private theorem below_one (small : v.natAbs < 2 ^ 31) :
    ((if (BitVec.ofInt 64 v).toNat < 1 then 1#64 else 0#64 : Word) =
      BitVec.ofInt 64 (boolNumber (v = 0))) ∧
    ((if 0 < (BitVec.ofInt 64 v).toNat then 1#64 else 0#64 : Word) =
      BitVec.ofInt 64 (boolNumber (v ≠ 0))) := by
  have same := operand_zero (v := v) (by omega)
  have zero : (BitVec.ofInt 64 v).toNat = 0 ↔ v = 0 := by
    rw [← decide_eq_true_iff (p := v = 0), ← same, beq_iff_eq, ← BitVec.toNat_inj]
    rfl
  unfold boolNumber
  by_cases null : v = 0
  · subst null
    decide
  · have : (BitVec.ofInt 64 v).toNat ≠ 0 := fun h => null (zero.mp h)
    refine ⟨?_, ?_⟩
    · rw [ite_eq_right (by omega)]
      simp [null]
    · rw [ite_eq_left (by omega)]
      simp [null]

private theorem runNot (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 5334, r, m⟩
    (Computed sp r m (BitVec.ofInt 64 (boolNumber (v = 0)))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, operand, small⟩ := h
  refine enterSlice mainSlice mainCode 104 linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [top, operand, constants.2, zero] 20
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], by rv_spots,
    (X86.StackReads.eight _ _ _).trans (below_one small).1⟩

private theorem runNotEqual (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 5230, r, m⟩
    (Computed sp r m (BitVec.ofInt 64 (boolNumber (v ≠ 0)))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, operand, small⟩ := h
  refine enterSlice mainSlice mainCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [top, operand, constants.2, zero] 20
  exact ⟨_, .refl, by dsimp only; decide, by simp [evalKept, put_apply], by rv_spots,
    (X86.StackReads.eight _ _ _).trans (below_one small).2⟩

/-- The handler selects the operation and stores its result. -/
theorem unaryCompute (linked : Linked p m) (room : Room p 65776 1744 0 sp) {S : Word × Nat}
    {base : Memory} {H : Heap (Data p)} (numeric : Numeric p H S base)
    {mine : List (Word × Nat)} {k : Nat} (work : HeapWork H S base m mine k)
    (top : r 2 = sp) (code : readLE m (sp + 204#64) 4 = word op)
    (operand : readLE m (sp + 240#64) 8 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 31)
    (is : op ∈ [0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92]) :
    CheckedArrives p ⟨evalEntry + 1590, r, m⟩
      (Computed sp r m (BitVec.ofInt 64 (unaryValue op v))) := by
  have range : 0x8b ≤ op ∧ op ≤ 0x92 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    omega
  obtain ⟨⟨pc, q, m'⟩, path, pcE, kept, same⟩ := unaryJump linked room (numeric.dispatch work)
    numeric.tableRead top code range.1 range.2
  dsimp only at pcE kept same
  subst pcE same
  have ready : Ready p sp m' q v := ⟨linked, room, numeric.one.now work, numeric.one.read,
    numeric.zero.now work, numeric.zero.read,
    (kept 2 (by decide) (by decide) (by decide)).trans top, operand, small⟩
  have run : CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 (unaryPlace op), q, m'⟩
      (Computed sp q m' (BitVec.ofInt 64 (unaryValue op v))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    rcases is with rfl | rfl | rfl | rfl | rfl | rfl
    · exact runAdd ready
    · exact runSub ready
    · exact runNegate ready
    · exact runAbs ready
    · exact runNot ready
    · exact runNotEqual ready
  obtain ⟨t, path2, pcT, kept2, keep, value⟩ := run
  refine ⟨t, path.trans path2, pcT, fun j mem => (kept2 j mem).trans ?_, keep, value⟩
  have : j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by
    revert j
    decide
  exact kept j this.1 this.2.1 this.2.2

end BtcLean.Impl.ISA.RV64.CoreEval
