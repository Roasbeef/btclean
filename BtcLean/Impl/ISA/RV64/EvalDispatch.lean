import BtcLean.Impl.ISA.RegionLiteral
import BtcLean.Impl.ISA.RV64.EvalCursor

/-!
  # The RV64 small-number dispatch in EvalScript

  EvalScript subtracts 0x4f from the opcode before indexing a table of
  signed 32-bit displacements. Index one belongs to OP_RESERVED. The
  remaining indices through 17 all select the same handler.

  Checked claims:
  * Both the sign extension and the later entry with a2 ready are checked.
  * The table bytes determine the indirect jump target for OP_1NEGATE
    and OP_1 through OP_16.
  * The linked calls pass the signed value and a temporary vector to
    the serializer, then that vector and the stack to emplace_back.
  * The table and both calls relocate with the same interpreter image.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

private def entry := isa_region coreRV64EvalScript 1318 122

/-- The linked range from the opcode test to the return site of the stack insertion. -/
def dispatch := entry.val

/-- The dispatch bytes come from the pinned interpreter at offset 1318. -/
theorem dispatch_eq : dispatch = region coreRV64EvalScript 1318 122 := entry.property

/-- The relative table address and both PC-relative calls reach the pinned
addresses after applying the interpreter's loader bias. -/
theorem destinations (bias : Word) :
    let site := bias + coreRV64EvalScriptBase + 1318
    site + 0x365c6e = bias + coreRV64EvalDispatchBase ∧
    site + -0x732 = bias + coreRV64ScriptNumBase ∧
    site + -0x1a28 = bias + coreRV64StackMoveBase := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

variable {p : Permissions} {m : Memory} {r : Nat → Word} {base : Word}

private theorem numericEntry {i : Nat} (limit : i ≤ 17) (valid : i ≠ 1) :
    readLE (Text.text 0#64 coreRV64EvalDispatch) (BitVec.ofNat 64 (4 * i)) 4 = 0xffc9a3f8 := by
  interval_cases i <;> first | contradiction | decide +kernel

private theorem offset {a : Word} {i : Nat}
    (tab : Text.Mapped a coreRV64EvalDispatch m) (limit : i ≤ 17) (valid : i ≠ 1) :
    readLE m (a + BitVec.ofNat 64 (4 * i)) 4 = 0xffc9a3f8 := by
  rw [← numericEntry limit valid]
  have byte (j : Nat) (hj : j < 4) :
      m (a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      Text.text 0#64 coreRV64EvalDispatch (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
    have inside : 4 * i + j < coreRV64EvalDispatch.size := by
      change 4 * i + j < 432
      omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, tab _ inside]
    have h : 4 * i + j < 2 ^ 64 := by omega
    rw [Text.text, BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    simp [inside]
  simp only [readLE]
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

private theorem arithmetic (i : Nat) (limit : i ≤ 17) :
    let x := BitVec.ofNat 64 (79 + i)
    let d := ((x + -79).truncate 32).signExtend 64
    ¬ (107#64).toNat < ((d.truncate 32).signExtend 64).toNat ∧
    d <<< 32 >>> 30 = BitVec.ofNat 64 (4 * i) ∧
    (x.truncate 32).signExtend 64 = x := by
  interval_cases i <;> decide

/-- One entry computes the opcode in a2. The base-version fast path
enters at the next instruction with that value already in a2. -/
def NumberEntry (base site : Word) (r : Nat → Word) : Prop :=
  site = base ∨ site = base + 4 ∧ r 12 = r 11

/-- For the 17 small-number opcodes the table jump selects the shared
handler and retains the opcode in a2. Memory is unchanged. -/
theorem jumpNumber {i : Nat} (limit : i ≤ 17) (valid : i ≠ 1)
    (code : Text.Mapped base dispatch m)
    (tab : Text.Mapped (base + 0x365c6e#64) coreRV64EvalDispatch m)
    (read : DataAccess p.readable (base + 0x365c6e#64 + BitVec.ofNat 64 (4 * i)) 4)
    (op : r 11 = BitVec.ofNat 64 (79 + i)) (ex : TextAccess p base dispatch.size)
    (site : Word := base) (entry : NumberEntry base site r := by exact .inl rfl) :
    CheckedArrives p ⟨site, r, m⟩ (fun t =>
      t.pc = base + 102 ∧ t.regs 12 = r 11 ∧ t.mem = m ∧
      ∀ j, j ≠ 12 → j ≠ 13 → j ≠ 14 → j ≠ 15 → t.regs j = r j) := by
  obtain ⟨within, shifted, same⟩ := arithmetic i limit
  have align := Guard.aligned_add (off := 102) ex.1 (by decide)
  rcases entry with h | ⟨h, ready⟩
  all_goals subst site
  case' inl => rw [← BitVec.add_zero base]
  all_goals
    rv_block code
    rw [op, ite_eq_right (by simpa using within)]
    rv_block code
    rw [shifted, BitVec.add_comm (BitVec.ofNat 64 (4 * i))]
    simp only [BitVec.reduceAdd, BitVec.reduceNeg]
    refine ⟨read, ?_⟩
    rw [offset tab limit valid, BitVec.add_comm _ (base + _), BitVec.add_assoc]
    refine ⟨_, .refl, align, ?_, rfl, ?_⟩
    · first | exact same | exact ready.trans op
    · intro j a b c d
      simp [put_apply, a, b, c, d]

private theorem value (i : Nat) (limit : i ≤ 17) :
    ((BitVec.ofNat 64 (79 + i) + -80).truncate 32).signExtend 64 =
      BitVec.ofNat 64 i - 1 := by
  interval_cases i <;> decide

/-- The checked dispatch and handler call the serializer with the signed
integer in a1 and a pointer to the temporary vector in a0 and s0. -/
theorem callNumber {i : Nat} (limit : i ≤ 17) (valid : i ≠ 1)
    (code : Text.Mapped base dispatch m)
    (tab : Text.Mapped (base + 0x365c6e#64) coreRV64EvalDispatch m)
    (read : DataAccess p.readable (base + 0x365c6e#64 + BitVec.ofNat 64 (4 * i)) 4)
    (op : r 11 = BitVec.ofNat 64 (79 + i)) (ex : TextAccess p base dispatch.size)
    (site : Word := base) (entry : NumberEntry base site r := by exact .inl rfl) :
    CheckedArrives p ⟨site, r, m⟩ (fun t =>
      t.pc = base + -0x732 ∧ t.regs 1 = base + 114 ∧ t.regs 8 = r 2 + 360 ∧
      t.regs 10 = r 2 + 360 ∧ t.regs 11 = BitVec.ofNat 64 i - 1 ∧ t.mem = m ∧
      ∀ j, j ≠ 1 → j ≠ 8 → (j < 10 ∨ 15 < j) → t.regs j = r j) := by
  obtain ⟨⟨pc, rs, heap⟩, path, dest, number, same, kept⟩ :=
    jumpNumber limit valid code tab read op ex site entry
  dsimp only at dest number same kept
  subst pc heap
  apply afterTrace path
  rv_block code
  rw [number, op, value i limit, kept 2 (by decide) (by decide) (by decide) (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j a b c
  have eq := kept j (by omega) (by omega) (by omega) (by omega)
  simp [put_apply, a, b, show j ≠ 10 by omega, show j ≠ 11 by omega, eq]

/-- At the serializer's return site the linked call passes the stack in
s1 and temporary vector in s0 to the move insertion helper. -/
theorem callMove (code : Text.Mapped base dispatch m) (ex : TextAccess p base dispatch.size) :
    CheckedArrives p ⟨base + 114, r, m⟩ (fun t =>
      t.pc = base + -0x1a28 ∧ t.regs 1 = base + 122 ∧ t.regs 10 = r 9 ∧
      t.regs 11 = r 8 ∧ t.mem = m ∧
      ∀ j, j ≠ 1 → j ≠ 10 → j ≠ 11 → t.regs j = r j) := by
  rv_block code
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j a b c
  simp [put_apply, a, b, c]

end BtcLean.Impl.ISA.RV64.Eval
