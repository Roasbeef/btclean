import BtcLean.Impl.ISA.X86.InterpreterUnaryTable

/-!
  # The thirteen binary operations on x86-64

  NUMEQUAL and NUMEQUALVERIFY share their code. The handler makes the
  difference after the push.

  Checked claims:
  * `binaryCompute`: R13 holds the result of the reference.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.Interpreter (boolNumber)

set_option maxRecDepth 65536

private def sameRaw := isa_region coreAMD64EvalScript 12029 28
private def mainRaw := isa_region coreAMD64EvalScript 12336 287

private def sameCode := sameRaw.val
private def mainCode := mainRaw.val

private def samePart : Slice := ⟨12029, sameCode, _, by decide +kernel, sameRaw.property⟩
private def mainPart : Slice := ⟨12336, mainCode, _, by decide +kernel, mainRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp : Word} {r : Nat → Word} {f : Flags} {op : Nat}
  {a b : Int}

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

/-- The result is in R13. -/
def Decided (sp fs : Word) (r : Nat → Word) (m : Memory) (x : Word) (t : State) : Prop :=
  t.pc = evalEntry + 12050 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
    t.regs 12 = r 12 ∧ t.regs 13 = x ∧ t.mem = m

/-- What the operations need: both operands and the constant zero. -/
private structure Pair (p : Permissions) (sp : Word) (m : Memory) (r : Nat → Word) (a b : Int) :
    Prop where
  linked : Linked p m
  room : StackRoom p 65760 1856 0 sp
  zero : readLE m coreAMD64NumberZero 8 = 0
  zeroRead : UserSpan p.readable coreAMD64NumberZero 8
  top : r 4 = sp
  frame : r 5 = sp + 1840#64
  lower : readLE m (sp + 224#64) 8 = BitVec.ofInt 64 a
  upper : readLE m (sp + 232#64) 8 = BitVec.ofInt 64 b
  smallA : a.natAbs < 2 ^ 31
  smallB : b.natAbs < 2 ^ 31

/-- The code of one operation. -/
private abbrev Runs (at_ : Nat) (value : Int → Int → Int) : Prop :=
  ∀ {p : Permissions} {m : Memory} {fs sp : Word} {r : Nat → Word} {f : Flags} {a b : Int},
    Pair p sp m r a b → CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 at_, r, f, m, fs⟩
      (Decided sp fs r m (BitVec.ofInt 64 (value a b)))

/-- A byte that has been set in a cleared register. -/
private theorem cleared (b : Bool) : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&&
    ~~~255#64 ||| if b = true then 1#64 else 0#64) = if b = true then 1#64 else 0#64 := by
  cases b <;> decide

/-- The bit of a comparison is the number of the reference. -/
private theorem chosen {b : Bool} {q : Prop} [Decidable q] (same : b = decide q) :
    (if b = true then 1#64 else 0#64) = BitVec.ofInt 64 (boolNumber q) := by
  subst same
  unfold boolNumber
  by_cases yes : q <;> simp [yes]

/-- Two operands are equal exactly if their words are. -/
private theorem operand_eq (smallA : a.natAbs < 2 ^ 31) (smallB : b.natAbs < 2 ^ 31) :
    (BitVec.ofInt 64 a == BitVec.ofInt 64 b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  refine ⟨fun same => ?_, fun same => same ▸ rfl⟩
  have := congrArg BitVec.toInt same
  rwa [operand_toInt (by omega), operand_toInt (by omega)] at this

/-- The address of the constant zero relative to the code. -/
private theorem zeroPlace : mainPart.base + 8009904#64 = coreAMD64NumberZero := by decide

private theorem runAdd : Runs 12604 (· + ·) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice mainPart mainCode 268 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    (BitVec.add_comm _ _).trans (BitVec.ofInt_add ..).symm, rfl⟩

private theorem runSub : Runs 12585 (· - ·) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice mainPart mainCode 249 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl, ?_, rfl⟩
  dsimp only
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
  rfl

private theorem runEqual : Runs 12029 (fun a b => boolNumber (a = b)) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice samePart sameCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper] 21
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    (cleared _).trans (chosen (operand_eq smallA smallB)), rfl⟩

private theorem runDiffer : Runs 12493 (fun a b => boolNumber (a ≠ b)) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice mainPart mainCode 157 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    (cleared _).trans (chosen (by rw [operand_eq smallA smallB, decide_not])), rfl⟩

private theorem runLess : Runs 12467 (fun a b => boolNumber (a < b)) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice mainPart mainCode 131 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    (cleared _).trans (chosen (by rw [operand_toInt (by omega), operand_toInt (by omega)])), rfl⟩

private theorem runGreater : Runs 12441 (fun a b => boolNumber (b < a)) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice mainPart mainCode 105 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    (cleared _).trans (chosen (by rw [operand_toInt (by omega), operand_toInt (by omega)])), rfl⟩

private theorem runUpTo : Runs 12415 (fun a b => boolNumber (a ≤ b)) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice mainPart mainCode 79 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    (cleared _).trans (chosen (by rw [operand_toInt (by omega), operand_toInt (by omega)])), rfl⟩

private theorem runDownTo : Runs 12388 (fun a b => boolNumber (b ≤ a)) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice mainPart mainCode 52 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
    (widened _ _).trans (chosen (by rw [operand_toInt (by omega), operand_toInt (by omega)])), rfl⟩

private theorem runEither : Runs 12519 (fun a b => boolNumber (a ≠ 0 ∨ b ≠ 0)) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  rw [← zeroPlace] at zero zeroRead
  have testA := operand_zero (v := a) (by omega)
  have testB := operand_zero (v := b) (by omega)
  refine enterSlice mainPart mainCode 183 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper, zero, testA]
  by_cases none : a = 0
  · simp only [none, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 code ex room [top, frame, lower, upper, testB]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      (widened _ _).trans (chosen (by simp)), rfl⟩
  · simp only [none, decide_false, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      by simp [none, boolNumber, put_apply], rfl⟩

private theorem runBoth : Runs 12561 (fun a b => boolNumber (a ≠ 0 ∧ b ≠ 0)) := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  rw [← zeroPlace] at zero zeroRead
  have testA := operand_zero (v := a) (by omega)
  have testB := operand_zero (v := b) (by omega)
  refine enterSlice mainPart mainCode 225 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper, zero, testA]
  by_cases none : a = 0
  · simp only [none, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 code ex room [top, frame]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      by simp [boolNumber, put_apply], rfl⟩
  · simp only [none, decide_false, Bool.not_false, ↓reduceIte]
    x86_steps 2 code ex room [top, frame, lower, upper, testB]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      (widened _ _).trans (chosen (by simp [none])), rfl⟩

private theorem runMin : Runs 12362 min := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice mainPart mainCode 26 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper]
  rw [operand_toInt (v := a) (by omega), operand_toInt (v := b) (by omega)]
  by_cases less : b < a
  · simp only [less, decide_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd, true_and]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      by simp [put_apply, min_eq_right less.le], rfl⟩
  · simp only [less, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc,
      BitVec.reduceAdd, true_and]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      by simp [put_apply, min_eq_left (not_lt.mp less)], rfl⟩

private theorem runMax : Runs 12336 max := by
  intro p m fs sp r f a b ⟨linked, room, zero, zeroRead, top, frame, lower, upper, smallA, smallB⟩
  refine enterSlice mainPart mainCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, lower, upper]
  rw [operand_toInt (v := a) (by omega), operand_toInt (v := b) (by omega)]
  by_cases less : a < b
  · simp only [less, decide_true, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd, true_and]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      by simp [put_apply, max_eq_right less.le], rfl⟩
  · simp only [less, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.add_assoc,
      BitVec.reduceAdd, true_and]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, frame, rfl,
      by simp [put_apply, max_eq_left (not_lt.mp less)], rfl⟩

/-- The handler selects the operation and leaves its result in R13. -/
theorem binaryCompute (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) {S : Word × Nat}
    {base : Memory} {H : Heap (Data p)} (numeric : Numeric p H S base)
    (work : Mapped coreAMD64NumberDispatchBase coreAMD64NumberDispatch m ∧
      readLE m coreAMD64NumberZero 8 = 0 ∧ readLE m coreAMD64NumberOne 8 = 1)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (code : readLE m (sp + 180#64) 4 = word op)
    (lower : readLE m (sp + 224#64) 8 = BitVec.ofInt 64 a)
    (upper : readLE m (sp + 232#64) 8 = BitVec.ofInt 64 b) (smallA : a.natAbs < 2 ^ 31)
    (smallB : b.natAbs < 2 ^ 31)
    (is : op ∈ [0x93, 0x94, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4]) :
    CheckedArrives p ⟨evalEntry + 11992, r, f, m, fs⟩
      (Decided sp fs r m (BitVec.ofInt 64 (binaryValue op a b))) := by
  have range : 0x93 ≤ op ∧ op ≤ 0xa4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    omega
  obtain ⟨safe, ⟨pc, q, f', m', fs'⟩, path, pcE, tls, kept, same⟩ := binaryJump (f := f) (fs := fs)
    linked room work.1 numeric.tableData.1 frame code range.1 range.2
  dsimp only at pcE tls kept same
  subst pcE tls same
  have ready : Pair p sp m' q a b := ⟨linked, room, work.2.1, numeric.zeroData.1,
    (kept 4 (by decide) (by decide)).trans top, (kept 5 (by decide) (by decide)).trans frame,
    lower, upper, smallA, smallB⟩
  have run : CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 (binaryPlace op), q, f', m', fs'⟩
      (Decided sp fs' q m' (BitVec.ofInt 64 (binaryValue op a b))) := by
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
  obtain ⟨-, t, path2, pcT, tlsT, topT, frameT, scriptT, value, memT⟩ := run
  exact ⟨safe, t, path.trans path2, pcT, tlsT, topT, frameT,
    scriptT.trans (kept 12 (by decide) (by decide)), value, memT⟩

end BtcLean.Impl.ISA.X86.Interpreter
