import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.RV64.StackSpill
import BtcLean.Impl.ISA.RV64.EvalCursor
import BtcLean.Impl.ISA.RV64.EvalMask
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The RV64 interpreter's call to GetScriptOp

  Each iteration reloads the size and recomputes the script end.
  The cursor, opcode and data vector addresses come from three slots
  in the interpreter frame.

  Checked claims:
  * The four saved signature arguments survive loop initialization.
  * The first iteration stores the references, clears conditional depth
    and initializes both counters and the disabled-opcode mask.
  * Inline and external storage reach the same linked reader with the
    represented end pointer, all three references and the return link.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word extend_small)

set_option maxRecDepth 65536

variable {base sp stop : Word} {r : Nat → Word} {m : Memory} {p : Permissions}

/-- At every load bias, the call's relative target is the pinned reader. -/
theorem readerTarget (bias : Word) :
    bias + coreRV64EvalScriptBase + 0xa50a = bias + coreRV64GetOpBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The frame contains the three references consumed by GetScriptOp. -/
def References (m : Memory) (sp : Word) : Prop :=
  readLE m (sp + 24) 8 = sp + 312 ∧ readLE m (sp + 32) 8 = sp + 204 ∧
  readLE m (sp + 40) 8 = sp + 208

/-- The reader receives the cursor address, script end, four-byte opcode
slot and data vector. The link returns to the first test of the result. -/
def ReaderCall (base : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 0xa50a ∧ t.regs 1 = base + 400 ∧ t.regs 10 = r 2 + 208 ∧
  t.regs 11 = r 27 ∧ t.regs 12 = r 2 + 204 ∧ t.regs 13 = r 2 + 312 ∧ t.mem = m ∧
  ∀ j, j ≠ 1 → (j < 10 ∨ 15 < j) → t.regs j = r j

set_option maxHeartbeats 1200000 in
-- Initialize the frame slots through the last store preceding the loop.
/-- The first iteration installs the three references, marks execution
active, installs the enabled bits and clears the depth and counters. The
signature arguments are unchanged. -/
theorem beginLoop (mapped : Text.Mapped base body m)
    (safe : DisjointRead sp 1744 base body.size)
    (write : Span p.writable sp 1744) (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (ex : TextAccess p base body.size) (carry : Bool := false) :
    CheckedArrives p ⟨base + 342, r, m⟩ (fun t =>
      t.pc = base + 372 ∧ t.regs 23 = 0 ∧ t.regs 24 = -1 ∧
      (∀ j, j ≠ 15 → j ≠ 23 → j ≠ 24 → t.regs j = r j) ∧
      References t.mem sp ∧ readLE t.mem (sp + 96) 8 = 0 ∧
      readLE t.mem (sp + 72) 8 = 0 ∧ readLE t.mem (sp + 64) 8 = enabledMask ∧
      WithInputs carry (Scan.Framed m t.mem sp 104) (SigKept sp m t.mem)) := by
  have area : DisjointRead sp 104 base body.size := by
    simpa using safe.storeField 0 104 (by decide)
  have initial : Scan.Framed m m sp 104 := fun _ _ _ => rfl
  rv_block mapped
  iterate 5 rv_spill mapped area top write aligned
  rename_i final kept
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_,
    WithInputs.intro (Scan.Framed.write (by decide) kept) ?_⟩
  · intro j a b c
    simp [put_apply, a, b, c]
  all_goals
    dsimp only
    simp (disch := decide) only [References, SigKept, store64, DisjointRead.read_field,
      Scan.read_eight, true_and, enabledMask] <;> decide

set_option maxHeartbeats 1200000 in
-- Both size paths reach the three loads immediately before the linked call.
/-- On either storage layout the linked call targets GetScriptOp and
passes the represented end and all three interpreter references. -/
theorem callReader (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (refs : References m (r 2)) (endAt : EndAt m (r 18) (r 27))
    (size : DataAccess p.readable (r 18 + 28) 4)
    (ptr : DataAccess p.readable (r 18) 8)
    (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 372, r, m⟩ (ReaderCall base r m) := by
  obtain ⟨data, n, header, bound, endPc⟩ := endAt
  obtain ⟨vec, op, cur⟩ := refs
  rv_block mapped
  refine ⟨size, ?_⟩
  rcases header with ⟨load, small, eq⟩ | ⟨load, start⟩
  case' inl =>
    subst data
    obtain ⟨le, shifted⟩ := inlineLength small
    rw [load, extend_small bound, ite_eq_right (by simpa using le)]
    rv_block mapped 390
    rw [shifted, endPc]
  case' inr =>
    obtain ⟨large, recover⟩ := Count.externalS bound
    unfold Count.sx at large recover
    rw [load, ite_eq_left (by simpa using large)]
    rv_block mapped
    refine ⟨ptr, ?_⟩
    rw [start, recover, endPc]
  all_goals
    rv_block mapped
    refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
      Spend.rvSlot access aligned (by decide) (by decide) (by decide),
      Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
    rw [vec, op, cur]
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro j a b
    simp [put_apply, a, show j ≠ 10 by omega, show j ≠ 11 by omega,
      show j ≠ 12 by omega, show j ≠ 13 by omega, show j ≠ 14 by omega, show j ≠ 15 by omega]

end BtcLean.Impl.ISA.RV64.Eval
