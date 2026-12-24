import BtcLean.Impl.ISA.RV64.DeletionCopy
import BtcLean.Impl.ISA.RV64.ExecuteStripTest

/-!
  # The separator test in RV64 removeOpcodeRaw

  After each successful tokenizer call the routine compares the published
  opcode with its argument. Until the first separator the output pointer is
  nil and nothing is copied.

  Checked claims:
  * The published opcode selects the separator arm or the token arm.
  * With a nil output, a token leads back to the loop.
  * With an output buffer, a separator leads back to the loop with the
    buffer unchanged.
  * An exhausted tokenizer returns the script for a nil output and the
    buffer otherwise.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp buf capAt lenAt : Word} {next : Nat}

/-- The loop registers before the next tokenizer call. -/
structure Looped (sp thread buf capAt lenAt : Word) (next : Nat) (m : Memory) (t : State) :
    Prop where
  /-- Execution is at the loop head. -/
  pc : t.pc = btcdRV64RemoveOpcodeRawBase + 158
  /-- The stack pointer is unchanged. -/
  stack : t.regs 2 = sp
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The tokenizer address. -/
  tok : t.regs 5 = sp + 88
  /-- The previous boundary is the cursor of the last call. -/
  last : t.regs 6 = word next
  /-- The output pointer. -/
  buf : t.regs 7 = buf
  /-- The output capacity. -/
  cap : t.regs 8 = capAt
  /-- The output length. -/
  len : t.regs 9 = lenAt
  /-- The tests write no memory. -/
  mem : t.mem = m

/-- The sign-extended cursor field is the cursor. -/
theorem cursor_word {a : Word} (small : next < 2 ^ 31)
    (slot : signed32 (readLE m a 4) = (next : Int)) :
    ((readLE m a 4).truncate 32).signExtend 64 = word next := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), word_signed (by omega)]
  exact slot

/-- The published opcode selects one of the two arms. -/
theorem tested {op : UInt8} (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (read : Span p.readable sp 225) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (yes : r 10 = 1) (recPtr : readLE m (sp + 128) 8 = record btcdRV64OpcodesBase op)
    (access : DataAccess p.readable (record btcdRV64OpcodesBase op) 1)
    (value : m (record btcdRV64OpcodesBase op) = op.toBitVec)
    (target : readLE m (sp + 224) 1 = 171) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 172, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveOpcodeRawBase + (if op = 171 then 196 else 300) ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, recPtr, target, readByte, value]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), access,
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases same : op = 171
  · subst same
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact ⟨_, .refl, rfl, stack, rfl, rfl⟩
  have different : op.toBitVec.zeroExtend 64 ≠ 171 := by
    intro eq
    apply same
    apply UInt8.toBitVec_inj.mp
    have bits := congrArg (BitVec.truncate 8) eq
    simpa using bits
  rw [ite_eq_left (bne_iff_ne.mpr different), ite_eq_right same]
  exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

/-- Before the first separator, a token only moves the previous boundary. -/
theorem tokenIdle (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (read : Span p.readable sp 225) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (nil : readLE m (sp + 176) 8 = 0) (cursor : signed32 (readLE m (sp + 116) 4) = (next : Int))
    (small : next < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 300, r, m⟩ (fun t =>
      ∃ capAt lenAt, Looped sp (r 27) 0 capAt lenAt next m t) := by
  rv_block mapped
  rw [stack, nil, ite_eq_right (by decide)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [stack]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped 158
  rw [stack, cursor_word small cursor]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, _, _, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After the first separator, another one leaves the buffer as it is. -/
theorem separatorAgain (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (read : Span p.readable sp 225) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (bufSlot : readLE m (sp + 176) 8 = buf) (some : buf ≠ 0)
    (capSlot : readLE m (sp + 64) 8 = capAt) (lenSlot : readLE m (sp + 56) 8 = lenAt)
    (cursor : signed32 (readLE m (sp + 116) 4) = (next : Int)) (small : next < 2 ^ 31) :
    CheckedArrives p ⟨btcdRV64RemoveOpcodeRawBase + 196, r, m⟩
      (Looped sp (r 27) buf capAt lenAt next m) := by
  rv_block mapped
  rw [stack, bufSlot, ite_eq_right (by simpa using some)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [stack, capSlot, lenSlot]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped 158
  rw [stack, cursor_word small cursor]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The two returns of an exhausted loop. -/
theorem exhausted {ptr back : Word} {changed : Bool}
    (mapped : Mapped btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw m)
    (ex : TextAccess p btcdRV64RemoveOpcodeRawBase btcdRV64RemoveOpcodeRaw.size)
    (read : Span p.readable sp 225) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (no : r 10 = 0) (bufSlot : readLE m (sp + 176) 8 = buf) (mode : buf ≠ 0 ↔ changed = true)
    (link : readLE m sp 8 = back) (even : back &&& ~~~1 = back)
    (head : (if changed then buf else readLE m (sp + 200) 8) = ptr)
    (lenSlot : readLE m (sp + if changed then 56 else 208) 8 = lenAt)
    (capSlot : readLE m (sp + if changed then 64 else 216) 8 = capAt) :
    RunToRet (some p) ⟨btcdRV64RemoveOpcodeRawBase + 172, r, m⟩ (fun t =>
      t.pc = back ∧ t.mem = m ∧ t.regs 2 = sp + 192 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = ptr ∧ t.regs 11 = lenAt ∧ t.regs 12 = capAt) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64RemoveOpcodeRawBase
      btcdRV64RemoveOpcodeRaw.size) := Need.some.mpr ex
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack, bufSlot]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  cases changed with
  | true =>
    simp only [↓reduceIte] at head lenSlot capSlot
    rw [ite_eq_right (by simpa using mode.mpr rfl)]
    rv_block mapped
    rw [stack, link, lenSlot, capSlot, even]
    exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
      Spend.rvSlot read aligned (by decide) (by decide) (by decide),
      ⟨aligned, by simpa using read.field 0 8 (by decide)⟩,
      rfl, trivial, rfl, trivial, head, rfl, rfl⟩
  | false =>
    have nil : buf = 0 := by
      by_contra other
      cases mode.mp other
    simp only [Bool.false_eq_true, ↓reduceIte] at head lenSlot capSlot
    rw [nil, ite_eq_left (by decide)]
    rv_block mapped
    rw [stack, link, head, lenSlot, capSlot, even]
    exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
      Spend.rvSlot read aligned (by decide) (by decide) (by decide),
      Spend.rvSlot read aligned (by decide) (by decide) (by decide),
      ⟨aligned, by simpa using read.field 0 8 (by decide)⟩,
      rfl, trivial, rfl, trivial, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Separators
