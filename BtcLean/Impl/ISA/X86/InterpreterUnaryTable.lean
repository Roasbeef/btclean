import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.X86.InterpreterNumberTable
import BtcLean.Impl.ISA.X86.InterpreterNumeric

/-!
  # The six unary operations on x86-64

  The code guards 1ADD, 1SUB, NEGATE and ABS against signed overflow. An
  operand of four bytes never gets there.

  Checked claims:
  * `unaryCompute`: the slot of the operand holds the result of the
    reference.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 65536

private def mainRaw := isa_region coreAMD64EvalScript 7545 432
private def farRaw := isa_region coreAMD64EvalScript 9234 74

private def mainCode := mainRaw.val
private def farCode := farRaw.val

private def mainPart : Slice := ⟨7545, mainCode, _, by decide +kernel, mainRaw.property⟩
private def farPart : Slice := ⟨9234, farCode, _, by decide +kernel, farRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp : Word} {r : Nat → Word} {f : Flags} {op : Nat}
  {v : Int}

/-- The operation of the unary opcode with the byte `op`. -/
def unaryValue (op : Nat) (v : Int) : Int :=
  if op = 0x8b then v + 1 else if op = 0x8c then v - 1 else if op = 0x8f then -v
  else if op = 0x90 then |v| else if op = 0x91 then boolNumber (v = 0) else boolNumber (v ≠ 0)

/-- The result is in the slot of the operand. -/
def Computed (sp fs : Word) (r : Nat → Word) (m : Memory) (x : Word) (t : State) : Prop :=
  t.pc = evalEntry + 7572 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
    t.regs 12 = r 12 ∧ Changes [(sp + 216#64, 8)] m t.mem ∧ readLE t.mem (sp + 216#64) 8 = x

/-- What the operations need: the operand and the two constants. -/
private structure Ready (p : Permissions) (sp : Word) (m : Memory) (r : Nat → Word) (v : Int) :
    Prop where
  linked : Linked p m
  room : StackRoom p 65760 1856 0 sp
  one : readLE m coreAMD64NumberOne 8 = 1
  oneRead : UserSpan p.readable coreAMD64NumberOne 8
  zero : readLE m coreAMD64NumberZero 8 = 0
  zeroRead : UserSpan p.readable coreAMD64NumberZero 8
  top : r 4 = sp
  frame : r 5 = sp + 1840#64
  operand : readLE m (sp + 216#64) 8 = BitVec.ofInt 64 v
  small : v.natAbs < 2 ^ 31

/-- The signed value of an operand. -/
theorem operand_toInt {v : Int} (small : v.natAbs < 2 ^ 32) : (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The addresses of the constants relative to the code. -/
private theorem constants : mainPart.base + 8014679#64 = coreAMD64NumberOne ∧
    mainPart.base + 8014695#64 = coreAMD64NumberZero := by decide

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

/-- A byte that has been set, and then widened. -/
theorem widened (x : Word) (b : Bool) : BitVec.zeroExtend 64 (BitVec.truncate (8 * 1)
    (x &&& ~~~255#64 ||| if b = true then 1#64 else 0#64)) = if b = true then 1#64 else 0#64 := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> bv_decide

private theorem runAdd (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 7733, r, f, m, fs⟩
    (Computed sp fs r m (BitVec.ofInt 64 (v + 1))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, frame, operand, small⟩ := h
  rw [← constants.1] at one oneRead
  have whole := linked
  have test : decide ((BitVec.ofInt 64 v).toInt ≤ (9223372036854775806#64).toInt) = true := by
    rw [operand_toInt (by omega)]
    exact decide_eq_true (by simp only [BitVec.reduceToInt]; omega)
  refine enterSlice mainPart mainCode 188 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, one, operand]
  rw [ite_eq_right (by decide)]
  x86_steps 1 code ex room [top, frame, one, operand]
  x86_steps 1 code ex room [top, frame, test, ↓reduceIte]
  refine enterSlice farPart farCode 22 whole rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    storeLE_changes, (StackReads.eight _ _ _).trans ?_⟩
  rw [BitVec.ofInt_add, BitVec.add_comm]
  rfl

private theorem runSub (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 7865, r, f, m, fs⟩
    (Computed sp fs r m (BitVec.ofInt 64 (v - 1))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, frame, operand, small⟩ := h
  rw [← constants.1] at one oneRead
  have whole := linked
  have test : decide ((9223372036854775809#64).toInt ≤ (BitVec.ofInt 64 v).toInt) = true := by
    rw [operand_toInt (by omega)]
    exact decide_eq_true (by simp only [BitVec.reduceToInt]; omega)
  refine enterSlice mainPart mainCode 320 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, one, operand]
  rw [ite_eq_right (by decide)]
  x86_steps 1 code ex room [top, frame, one, operand]
  x86_steps 1 code ex room [top, frame, test, ↓reduceIte]
  refine enterSlice farPart farCode 59 whole rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    storeLE_changes, (StackReads.eight _ _ _).trans ?_⟩
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add]
  rfl

/-- The negation of an operand. -/
private theorem runMinus (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 0 = BitVec.ofInt 64 v)
    (small : v.natAbs < 2 ^ 31) : CheckedArrives p ⟨evalEntry + 7831, r, f, m, fs⟩
      (Computed sp fs r m (BitVec.ofInt 64 (-v))) := by
  refine enterSlice mainPart mainCode 286 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, at_, not_least small, Bool.false_eq_true, ↓reduceIte] 27
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    storeLE_changes, (StackReads.eight _ _ _).trans BitVec.ofInt_neg.symm⟩

private theorem runNegate (h : Ready p sp m r v) :
    CheckedArrives p ⟨evalEntry + 7824, r, f, m, fs⟩
      (Computed sp fs r m (BitVec.ofInt 64 (-v))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, frame, operand, small⟩ := h
  have whole := linked
  refine enterSlice mainPart mainCode 279 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, operand] 286
  exact runMinus whole room top frame rfl small

private theorem runAbs (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 7952, r, f, m, fs⟩
    (Computed sp fs r m (BitVec.ofInt 64 |v|)) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, frame, operand, small⟩ := h
  rw [← constants.2] at zero zeroRead
  have whole := linked
  refine enterSlice mainPart mainCode 407 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, operand, zero]
  rw [operand_toInt (by omega), BitVec.toInt_zero]
  by_cases pos : 0 ≤ v
  · rw [decide_eq_true pos, ite_eq_left rfl, abs_of_nonneg pos]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, .refl,
      operand⟩
  · rw [decide_eq_false pos, ite_eq_right Bool.false_ne_true, abs_of_neg (by omega)]
    x86_steps 1 code ex room [top, frame]
    exact runMinus whole room top frame rfl small

private theorem runNot (h : Ready p sp m r v) : CheckedArrives p ⟨evalEntry + 7701, r, f, m, fs⟩
    (Computed sp fs r m (BitVec.ofInt 64 (boolNumber (v = 0)))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, frame, operand, small⟩ := h
  rw [← constants.2] at zero zeroRead
  have same := operand_zero (v := v) (by omega)
  refine enterSlice mainPart mainCode 156 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [top, frame, operand, zero, same, widened] 27
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    storeLE_changes, (StackReads.eight _ _ _).trans ?_⟩
  unfold boolNumber
  by_cases null : v = 0 <;> simp [null]

private theorem runNotEqual (h : Ready p sp m r v) :
    CheckedArrives p ⟨evalEntry + 7545, r, f, m, fs⟩
      (Computed sp fs r m (BitVec.ofInt 64 (boolNumber (v ≠ 0)))) := by
  obtain ⟨linked, room, one, oneRead, zero, zeroRead, top, frame, operand, small⟩ := h
  rw [← constants.2] at zero zeroRead
  have same := operand_zero (v := v) (by omega)
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, operand, zero, same, widened] 27
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    storeLE_changes, (StackReads.eight _ _ _).trans ?_⟩
  unfold boolNumber
  by_cases null : v = 0 <;> simp [null]

/-- The handler selects the operation and stores its result. -/
theorem unaryCompute (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) {S : Word × Nat}
    {base : Memory} {H : Heap (Data p)} (numeric : Numeric p H S base)
    (work : Mapped coreAMD64NumberDispatchBase coreAMD64NumberDispatch m ∧
      readLE m coreAMD64NumberZero 8 = 0 ∧ readLE m coreAMD64NumberOne 8 = 1)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (code : readLE m (sp + 180#64) 4 = word op)
    (operand : readLE m (sp + 216#64) 8 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 31)
    (is : op ∈ [0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92]) :
    CheckedArrives p ⟨evalEntry + 2527, r, f, m, fs⟩
      (Computed sp fs r m (BitVec.ofInt 64 (unaryValue op v))) := by
  have range : 0x8b ≤ op ∧ op ≤ 0x92 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    omega
  obtain ⟨safe, ⟨pc, q, f', m', fs'⟩, path, pcE, tls, kept, same⟩ := unaryJump (f := f) (fs := fs)
    linked room work.1 numeric.tableData.1 frame code range.1 range.2
  dsimp only at pcE tls kept same
  subst pcE tls same
  have ready : Ready p sp m' q v := ⟨linked, room, work.2.2, numeric.oneData.1, work.2.1,
    numeric.zeroData.1, (kept 4 (by decide) (by decide)).trans top,
    (kept 5 (by decide) (by decide)).trans frame, operand, small⟩
  have run : CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 (unaryPlace op), q, f', m', fs'⟩
      (Computed sp fs' q m' (BitVec.ofInt 64 (unaryValue op v))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    rcases is with rfl | rfl | rfl | rfl | rfl | rfl
    · exact runAdd ready
    · exact runSub ready
    · exact runNegate ready
    · exact runAbs ready
    · exact runNot ready
    · exact runNotEqual ready
  obtain ⟨-, t, path2, pcT, tlsT, topT, frameT, scriptT, keep, value⟩ := run
  exact ⟨safe, t, path.trans path2, pcT, tlsT, topT, frameT,
    scriptT.trans (kept 12 (by decide) (by decide)), keep, value⟩

end BtcLean.Impl.ISA.X86.Interpreter
