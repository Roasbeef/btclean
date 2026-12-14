import BtcLean.Impl.ISA.RV64.EvalOpcode
import BtcLean.Impl.ISA.RV64.EvalOverCount


/-!
  # From RV64 EvalScript entry to the first selected handler

  The reader consumes one byte. The interpreter checks the operation
  count and disabled mask, then selects the next branch. Exclude
  OP_CODESEPARATOR here because it checks a separate policy bit.

  Checked claims:
  * Every first byte above OP_PUSHDATA4 other than OP_CODESEPARATOR
    reaches its linked handler with the original live registers,
    the opcode in a1 and the cleanup frame ready.
  * The count update leaves the external memory frame intact.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail : List UInt8}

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
  obtain ⟨⟨pc, rs, heap⟩, run, ⟨site, ⟨top, gp, tp, stk, scr, err⟩, ok, ver,
    index, active, endPtr, _, _, old, _, _, opcode, vec⟩, frame, mask, saved, exit⟩ :=
    firstTokenWithMask prog size (.inr high)
  dsimp only at site top gp tp stk scr err ok ver index active endPtr old opcode vec frame mask exit
  subst pc
  have noData : (readLE heap (sp + 320) 8 - readLE heap (sp + 312) 8).toNat ≤ 520 := by
    have endPtr := vec.2.1
    rw [BitVec.add_assoc] at endPtr
    rw [vec.1, show readLE heap (sp + 320) 8 = 0 from endPtr]
    decide
  have tab := Numeric.mappedAfterRead frame reader apart table
  obtain ⟨⟨pc, regs, out⟩, path, target, mem, op1, op2, keep⟩ :=
    dispatchOpcode (r := rs) (op := op) (count := 0) exit.image exit.exec
      (top.symm ▸ prog.ready.safe) tab (top.symm ▸ apart.1) (fun _ _ => read)
      (top.symm ▸ prog.access) (top.symm ▸ prog.write) (top.symm ▸ prog.aligned)
      ok ver active (top.symm ▸ noData) (top.symm ▸ opcode)
      (fun h => (ordinary h).elim) (top.symm ▸ mask) (top.symm ▸ old) (by decide)
  dsimp only at target mem op1 op2 keep
  rw [top] at mem
  subst pc out
  have same : ∀ j, j ∉ [8, 11, 12, 13, 14, 15] → regs j = rs j :=
    fun j hj => keep j hj (fun h => (ordinary h).elim)
  have cur : ExitFrame p saved (if 96 < op.toNat then charged heap sp 0 else heap)
      base sp guard canary r := by
    split
    · exact exit.charge prog.ready.safe 0
    · exact exit
  refine ⟨_, run.trans path, rfl, ⟨(same 2 (by decide)).trans top,
    (same 3 (by decide)).trans gp, (same 4 (by decide)).trans tp, (same 9 (by decide)).trans stk,
    (same 18 (by decide)).trans scr, (same 19 (by decide)).trans err⟩, op1, op2,
    (same 22 (by decide)).trans ver, (same 23 (by decide)).trans index,
    (same 24 (by decide)).trans active, (same 27 (by decide)).trans endPtr, ?_, _, cur⟩
  split
  · exact frame.charge 0
  · exact frame

end BtcLean.Impl.ISA.RV64.Eval
