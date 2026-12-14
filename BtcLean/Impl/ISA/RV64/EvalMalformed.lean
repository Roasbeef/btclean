import BtcLean.Impl.ISA.RV64.EvalReaderFailed
import BtcLean.Impl.ISA.RV64.EvalBadOpcode
import BtcLean.Impl.ISA.RV64.EvalOverCount

/-!
  # Malformed first push in the linked RV64 interpreter

  The interpreter initializes its frame and calls GetScriptOp with
  an empty data vector. Failure needs no allocation or stack cleanup.

  Checked claims:
  * Any malformed initial push in a base script within the byte limit
    returns false with optional status 15.
  * The return restores the caller and preserves every read outside the
    two stack frames, execution fields and status slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail : List UInt8}

/-- If the first length or payload is truncated, EvalScript returns
false and reports SCRIPT_ERR_BAD_OPCODE without any external calls. -/
theorem returns_malformed (prog : Program p m base sp guard canary r data stop (op :: tail))
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (bad : Script.Token.read op tail = none) :
    Returns p ⟨base, r, m⟩ (Failed 15 r m sp) := by
  obtain ⟨⟨pc, rs, mem⟩, init, waiting, frame, reader, atEnd, view, saved, exit⟩ :=
    firstReader prog small
  obtain ⟨atLoop, live, _, _, _, last, refs, _, _, _, cursor, empty, _, _⟩ := waiting.1
  dsimp only at atLoop live last refs cursor empty frame reader atEnd view exit
  subst pc
  have stack := live.1
  have script := live.2.2.2.2.1
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at code fetch
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  obtain ⟨⟨pc, regs, heap⟩, path, dest, restored, keep, failed, _, _⟩ :=
    readFailed (r := rs) code (stack.symm ▸ prog.access) (stack.symm ▸ prog.write)
      (stack.symm ▸ prog.aligned) (stack.symm ▸ refs) (by rw [script, last]; exact atEnd)
      (script.symm ▸ prog.size) (script.symm ▸ prog.ptr) ex
      (stack.symm ▸ reader) (last.symm ▸ view) (stack.symm ▸ cursor) (stack.symm ▸ prog.script.1)
      (stack.symm ▸ prog.check.2.2.2.2.2.2.1) readable bad (stack.symm ▸ empty)
  dsimp only at dest restored keep failed
  subst pc
  rw [stack] at keep
  have current := exit.afterReader keep reader.cell.2.2 reader.key.2
    (path.mapped exit.image exit.exec.2)
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte] at restored
  obtain ⟨_, top, gp, tp, _, _, _, err, _⟩ := restored
  obtain ⟨_, gp0, tp0, _, _, err0⟩ := live
  apply Returns.prepend (init.trans path)
  obtain ⟨before, t, run, ret, step, addr, savedRegs, no, status⟩ :=
    returns_failedRead current failed (top.trans stack) (gp.trans gp0) (tp.trans tp0)
      (err.trans err0)
  refine ⟨before, t, run, ret, step, addr, savedRegs, no, heap, ?_, status⟩
  intro a n child parent
  exact (keep _ _ (clearSlots child parent)).trans (frame a n child parent)

end BtcLean.Impl.ISA.RV64.Eval
