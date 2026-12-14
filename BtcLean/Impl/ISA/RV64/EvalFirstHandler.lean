import BtcLean.Impl.ISA.RV64.EvalOpcode
import BtcLean.Impl.ISA.RV64.EvalOverCount

/-!
  # From RV64 EvalScript entry to a selected handler

  The reader consumes one byte. The interpreter checks the operation
  count and disabled mask, then selects the next branch. Exclude
  OP_CODESEPARATOR here because it checks a separate policy bit.

  Checked claims:
  * Dispatch retains the base version in s5.
  * At any active one-byte read other than OP_CODESEPARATOR the
    linked dispatch preserves the index, caller and cleanup frame.
  * Every first byte above OP_PUSHDATA4 other than OP_CODESEPARATOR
    reaches its linked handler with the original live registers,
    the opcode in a1 and the cleanup frame ready.
  * Dispatch preserves the next byte and the empty condition stack.
  * The count update leaves the external memory frame intact.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail : List UInt8}

/-- The selected handler has the current opcode, position and
live caller registers. Its memory retains the caller frame. -/
def AtHandler (p : Permissions) (m : Memory) (r : Nat → Word)
    (base sp guard canary stop : Word) (pos count : Nat) (op : UInt8) (t : State) : Prop :=
  t.pc = base + opcodeOffset op count ∧ Live r sp t.regs ∧
  t.regs 11 = word op.toNat ∧ (CopiesOpcode op count → t.regs 12 = word op.toNat) ∧
  t.regs 22 = 0 ∧ t.regs 23 = word pos ∧ t.regs 24 = -1 ∧ t.regs 27 = stop ∧
  AfterRead r m t.mem sp ∧ ∃ saved, ExitFrame p saved t.mem base sp guard canary r

/-- With room to charge or an uncounted opcode, the handler and
the opcode copies agree with dispatch at count zero. -/
theorem AtHandler.withRoom {pos count : Nat} {t : State}
    (h : AtHandler p m r base sp guard canary stop pos count op t)
    (room : count < 201 ∨ op.toNat ≤ 96) :
    AtHandler p m r base sp guard canary stop pos 0 op t := by
  rcases room with room | low
  · simpa only [AtHandler, opcodeOffset, CopiesOpcode, room, ite_true, show 0 < 201 by decide]
      using h
  simpa only [AtHandler, opcodeOffset, CopiesOpcode, low, ite_true, true_or] using h

/-- Dispatch retains the cursor, condition depth and s5. The only
memory change is the operation count store for a counted opcode. -/
theorem handlerAtWithState {pos count : Nat} {start : Word} {bytes : List UInt8} {t : State}
    {saved : Memory} (prog : Program p m base sp guard canary r start stop bytes)
    (decoded : DecodedAt base sp data stop pos count op r t)
    (frame : AfterRead r m t.mem sp) (mask : readLE t.mem (sp + 64) 8 = enabledMask)
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (limit : count ≤ 201) (ordinary : op.toNat ≠ 171)
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : 78 < op.toNat → CopiesOpcode op count → op.toNat - 79 ≤ 107 → DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4)
    (carry : Bool := false) :
    CheckedArrives p t (fun u =>
      WithInputs carry (AtHandler p m r base sp guard canary stop pos count op u)
        (u.regs 21 = t.regs 21) ∧
        readLE u.mem (sp + 208) 8 = data + 1 ∧ readLE u.mem (sp + 96) 8 = 0 ∧
        u.mem = if 96 < op.toNat then charged t.mem sp count else t.mem) := by
  obtain ⟨pc, rs, heap⟩ := t
  obtain ⟨site, ⟨top, gp, tp, stk, scr, err⟩, ok, ver,
    index, active, endPtr, _, depth, old, _, cursor, opcode, vec⟩ := decoded
  dsimp only at site top gp tp stk scr err ok ver index active endPtr depth old cursor opcode vec
  dsimp only at frame mask exit
  subst pc
  have noData : (readLE heap (sp + 320) 8 - readLE heap (sp + 312) 8).toNat ≤ 520 := by
    have endPtr := vec.2.1
    rw [BitVec.add_assoc] at endPtr
    rw [vec.1, show readLE heap (sp + 320) 8 = 0 from endPtr]
    decide
  have tab := Numeric.mappedAfterRead frame reader apart table
  obtain ⟨⟨pc, regs, out⟩, path, target, mem, op1, op2, keep⟩ :=
    dispatchOpcode (r := rs) (op := op) (count := count) exit.image exit.exec
      (top.symm ▸ prog.ready.safe) tab (top.symm ▸ apart.1) read
      (top.symm ▸ prog.access) (top.symm ▸ prog.write) (top.symm ▸ prog.aligned)
      ok ver active (top.symm ▸ noData) (top.symm ▸ opcode)
      (fun h => (ordinary h).elim) (top.symm ▸ mask) (top.symm ▸ old) limit
  dsimp only at target mem op1 op2 keep
  rw [top] at mem
  subst pc out
  have same : ∀ j, j ∉ [8, 11, 12, 13, 14, 15] → regs j = rs j :=
    fun j hj => keep j hj (fun h => (ordinary h).elim)
  have cur : ExitFrame p saved (if 96 < op.toNat then charged heap sp count else heap)
      base sp guard canary r := by
    split
    · exact exit.charge prog.ready.safe count
    · exact exit
  refine ⟨_, path, WithInputs.intro ⟨rfl, ⟨(same 2 (by decide)).trans top,
    (same 3 (by decide)).trans gp, (same 4 (by decide)).trans tp, (same 9 (by decide)).trans stk,
    (same 18 (by decide)).trans scr, (same 19 (by decide)).trans err⟩, op1, op2,
    (same 22 (by decide)).trans ver, (same 23 (by decide)).trans index,
    (same 24 (by decide)).trans active, (same 27 (by decide)).trans endPtr, ?_, _, cur⟩
    (same 21 (by decide)), ?_⟩
  · split
    · exact frame.charge count
    · exact frame
  split
  · simp (disch := decide) only [charged, DisjointRead.read_field]
    exact ⟨cursor, depth, trivial⟩
  exact ⟨cursor, depth, rfl⟩

/-- Dispatch retains the reader's next byte and balanced condition
stack, including when it charges a counted operation. -/
theorem handlerAtWithCursor {pos count : Nat} {start : Word} {bytes : List UInt8} {t : State}
    {saved : Memory} (prog : Program p m base sp guard canary r start stop bytes)
    (decoded : DecodedAt base sp data stop pos count op r t)
    (frame : AfterRead r m t.mem sp) (mask : readLE t.mem (sp + 64) 8 = enabledMask)
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (limit : count ≤ 201) (ordinary : op.toNat ≠ 171)
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : 78 < op.toNat → CopiesOpcode op count → op.toNat - 79 ≤ 107 → DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    CheckedArrives p t (fun u =>
      AtHandler p m r base sp guard canary stop pos count op u ∧
        readLE u.mem (sp + 208) 8 = data + 1 ∧ readLE u.mem (sp + 96) 8 = 0) := by
  obtain ⟨u, trace, state, cursor, depth, _⟩ :=
    handlerAtWithState prog decoded frame mask exit limit ordinary table apart reader read
  exact ⟨u, trace, state, cursor, depth⟩

/-- After a successful token read with an empty data vector, the
linked dispatch reaches the handler for the current operation count.
This includes the count error at 201 for a counted instruction. -/
theorem handlerAt {pos count : Nat} {start : Word} {bytes : List UInt8} {t : State}
    {saved : Memory} (prog : Program p m base sp guard canary r start stop bytes)
    (decoded : DecodedAt base sp data stop pos count op r t)
    (frame : AfterRead r m t.mem sp) (mask : readLE t.mem (sp + 64) 8 = enabledMask)
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (limit : count ≤ 201) (ordinary : op.toNat ≠ 171)
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : 78 < op.toNat → CopiesOpcode op count → op.toNat - 79 ≤ 107 → DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    CheckedArrives p t (AtHandler p m r base sp guard canary stop pos count op) := by
  obtain ⟨u, path, atOp, _⟩ :=
    handlerAtWithCursor prog decoded frame mask exit limit ordinary table apart reader read
  exact ⟨u, path, atOp⟩

/-- For a one-byte first token above OP_PUSHDATA4 other than
OP_CODESEPARATOR, the linked interpreter reaches the selected
handler with the opcode, caller arguments and cleanup frame intact. -/
theorem firstHandler (prog : Program p m base sp guard canary r data stop (op :: tail))
    (size : (op :: tail).length ≤ 10000) (high : 78 < op.toNat) (ordinary : op.toNat ≠ 171)
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : op.toNat - 79 ≤ 107 → DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + opcodeOffset op 0 ∧ Live r sp t.regs ∧
      t.regs 11 = word op.toNat ∧ (CopiesOpcode op 0 → t.regs 12 = word op.toNat) ∧
      t.regs 22 = 0 ∧ t.regs 23 = 0 ∧ t.regs 24 = -1 ∧ t.regs 27 = stop ∧
      AfterRead r m t.mem sp ∧ ∃ saved, ExitFrame p saved t.mem base sp guard canary r) := by
  obtain ⟨t, path, decoded, frame, mask, saved, exit⟩ :=
    firstTokenWithMask prog size (.inr high)
  obtain ⟨u, run, result⟩ :=
    handlerAt prog decoded frame mask exit (by decide) ordinary table apart reader
      (fun _ _ => read)
  exact ⟨u, path.trans run, result⟩

end BtcLean.Impl.ISA.RV64.Eval
