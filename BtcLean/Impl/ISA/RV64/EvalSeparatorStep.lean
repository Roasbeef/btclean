import BtcLean.Impl.ISA.RV64.EvalSeparatorNext
import BtcLean.Impl.ISA.Spend.Separator

/-!
  # One active base OP_CODESEPARATOR in the linked RV64 interpreter

  The reader has consumed the separator, and another byte follows.
  Counted operations and opcode positions can differ. The byte cursor
  can differ from both after a multi-byte push.

  Checked claims:
  * The linked machine reaches the next loop iteration and agrees
    with the Script step on the operation count, opcode position
    and script suffix.
  * Its only writes are the count word, the saved suffix pointer
    and the execution data position field.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base a b data start : Word} {nextByte : Nat}

/-- After a successful separator read, the linked interpreter reaches
the next iteration with the operation count, opcode position and suffix
computed by the independent base interpreter. -/
theorem stepSeparator (ctx : Script.Context) (s : Script.ExecState)
    (version : ctx.sigVersion = .base) (running : s.conditions.all id = true)
    (room : s.opCount < 201) (small : s.opcodePosition < 10000)
    (fits : s.stack.length + s.altStack.length ≤ 1000)
    (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (safe : DisjointRead (r 2) 1744 base coreRV64EvalScript.size)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (success : r 10 = 1) (baseMode : r 22 = 0) (active : r 24 = -1)
    (size : readLE m (r 2 + 320) 8 = readLE m (r 2 + 312) 8)
    (arg : readLE m (r 2 + 204) 4 = word 171)
    (policy : readLE m (r 2 + 56) 8 &&& 0x10000 = 0)
    (old : readLE m (r 2 + 72) 8 = word s.opCount)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (sep : DisjointRead (r 2) 1744 (r 9) 24)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (apart : DisjointRead (r 2) 1744 (base + 0x2ab478#64) 8)
    (first : readLE m (r 9) 8 = a)
    (finish : readLE m (r 9 + 8) 8 = a + word (24 * s.stack.length))
    (alt : readLE m (r 2 + 336) 8 = b)
    (last : readLE m (r 2 + 344) 8 = b + word (24 * s.altStack.length))
    (cursor : readLE m (r 2 + 208) 8 = start + word nextByte) (index : r 23 = word s.opcodePosition)
    (range : start.toNat + nextByte < 2 ^ 64)
    (more : (start + word nextByte).toNat < (r 27).toNat)
    (field : readLE m (r 2 + 80) 8 = data) (output : Output p (r 2) (data + 36) 4) :
    CheckedArrives p ⟨base + 400, r, m⟩ (fun t =>
      t.pc = base + 372 ∧
      t.mem = separated (charged m (r 2) s.opCount) (r 2) data (word s.opcodePosition) ∧
      (readLE t.mem (data + 36) 4).truncate 32 = (UInt32.ofNat s.opcodePosition).toBitVec ∧
      (∀ j, j ∉ [8, 11, 12, 13, 14, 15, 20, 23, 25, 26] → t.regs j = r j) ∧
      ∃ next mark, Script.Interpreter.step ctx ⟨171, []⟩ nextByte s = .ok next ∧
        next.codeSeparator = some mark ∧ readLE t.mem (r 2 + 48) 8 = start + word mark.byteAfter ∧
        (readLE t.mem (r 2 + 48) 8).toNat = start.toNat + mark.byteAfter ∧
        readLE t.mem (r 2 + 72) 8 = word next.opCount ∧ t.regs 23 = word next.opcodePosition) := by
  have fitsBody : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 1408
  have span := region_span ex.2 fitsBody
  have gap := region_apart safe fitsBody
  rw [BitVec.add_zero] at code span gap
  obtain ⟨⟨pc, q, heap⟩, path, addr, op, same, saved⟩ :=
    charge code gap access write aligned success baseMode (by rw [size, BitVec.sub_self]; decide)
      arg (by decide) (by decide) old (by omega) ⟨ex.1, span⟩
  dsimp only at addr op same saved
  rw [ite_eq_left room] at addr
  subst pc heap
  have full := image.afterStore 8 (word (s.opCount + 1)) (safe.storeField 72 8 (by decide))
  have factor := inv.afterStore 8 (word (s.opCount + 1)) (apart.storeField 72 8 (by decide))
  have clear := sep.storeField 72 8 (by decide)
  have left : DisjointRead (r 2 + 72) 8 (r 9) 8 := by
    simpa using clear.field 0 8 (by decide)
  have right : DisjointRead (r 2 + 72) 8 (r 9 + 8) 8 := clear.field 8 8 (by decide)
  have sp := saved 2 (by decide)
  have stk := saved 9 (by decide)
  have run := separatorNext (r := q) (a := a) (b := b) (data := data) (start := start)
    (pos := s.opcodePosition) (nextByte := nextByte) (n := s.stack.length) (k := s.altStack.length)
    full ex (sp.symm ▸ access) (sp.symm ▸ write) (sp.symm ▸ aligned) op
    ((saved 24 (by decide)).trans active)
    (by rw [sp]; simp (disch := decide) only [DisjointRead.read_field, policy])
    (stk.symm ▸ stack) (stk.symm ▸ sa) factor read
    (by rw [stk]; exact (left.read_store m _).trans first)
    (by rw [stk]; exact (right.read_store m _).trans finish)
    (by rw [sp]; simp (disch := decide) only [DisjointRead.read_field, alt])
    (by rw [sp]; simp (disch := decide) only [DisjointRead.read_field, last])
    fits (by rw [sp]; simp (disch := decide) only [DisjointRead.read_field, cursor])
    ((saved 23 (by decide)).trans index) (by rw [saved 27 (by decide)]; exact more) small
    (by rw [sp]; simp (disch := decide) only [DisjointRead.read_field, field])
    (sp.symm ▸ output)
  obtain ⟨t, bodyRun, dest, mem, pos, suffix, ordinal, kept⟩ := run
  rw [sp] at mem suffix
  refine ⟨t, path.trans bodyRun, dest, mem, ordinal, ?_, _,
    Script.CodeSeparator.executed nextByte (UInt32.ofNat s.opcodePosition) false,
    Spend.step_separator ctx s nextByte version running room fits, rfl, suffix, ?_, ?_, pos⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨j8, j11, j12, j13, j14, j15, j20, j23, j25, j26⟩ := hj
    exact (kept j (by simp [j11, j12, j13, j14, j15, j20, j23, j25, j26])).trans
      (saved j (by simp [j8, j11, j14, j15]))
  · rw [suffix, Script.CodeSeparator.executed_byteAfter, word, BitVec.toNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show nextByte < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt range]
  · have status : DisjointRead (data + 36) 4 (r 2 + 72) 8 := output.2.field 72 8 (by decide)
    rw [mem, separated, status.read_store]
    simp (disch := decide) only [store64, DisjointRead.read_field]
    exact readLE_store64 m _ _

end BtcLean.Impl.ISA.RV64.Eval
