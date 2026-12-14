import BtcLean.Impl.ISA.RV64.EvalReaderFailed
import BtcLean.Impl.ISA.RV64.EvalBadOpcode
import BtcLean.Impl.ISA.RV64.EvalOverCount

/-!
  # Malformed pushes in the linked RV64 interpreter

  The interpreter initializes its frame and calls GetScriptOp with
  an empty data vector. Failure needs no allocation or stack cleanup.

  Checked claims:
  * A reader failure at any active cursor with empty work vectors
    returns false with the bad opcode status.
  * Any malformed initial push in a base script within the byte limit
    returns false with optional status 15.
  * The return restores the caller and preserves every read outside the
    two stack frames, execution fields and status slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail : List UInt8}

/-- At any active reader entry, a truncated token returns false with
the bad opcode error. No assumption about the completed opcode count
is needed because token decoding precedes the operation limit check. -/
theorem returns_malformedAt {start : Word} {bytes : List UInt8} {t : State}
    {pos count : Nat} {saved : Memory}
    (prog : Program p m base sp guard canary r start stop bytes)
    (waiting : Waiting base sp data stop pos count r t)
    (frame : AfterRead r m t.mem sp)
    (reader : Reader p t.mem base sp guard data (op :: tail).length)
    (atEnd : EndAt t.mem (r 11) stop) (view : ScriptRange t.mem data stop (op :: tail))
    (exit : ExitFrame p saved t.mem base sp guard canary r)
    (apart : DisjointRead sp 1744 data (op :: tail).length)
    (readable : Span p.readable data (op :: tail).length) (bad : Script.Token.read op tail = none) :
    Returns p t (Failed 15 r m sp) := by
  obtain ⟨pc, rs, mem⟩ := t
  obtain ⟨atLoop, live, _, _, _, last, refs, _, _, _, cursor, empty, _, _⟩ := waiting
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
      (stack.symm ▸ reader) (last.symm ▸ view) (stack.symm ▸ cursor) (stack.symm ▸ apart)
      (stack.symm ▸ prog.check.2.2.2.2.2.2.1) readable bad (stack.symm ▸ empty)
  dsimp only at dest restored keep failed
  subst pc
  rw [stack] at keep
  have current := exit.afterReader keep reader.cell.2.2 reader.key.2
    (path.mapped exit.image exit.exec.2)
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte] at restored
  obtain ⟨_, top, gp, tp, _, _, _, err, _⟩ := restored
  obtain ⟨_, gp0, tp0, _, _, err0⟩ := live
  apply Returns.prepend path
  obtain ⟨before, t, run, ret, step, addr, savedRegs, no, status⟩ :=
    returns_failedRead current failed (top.trans stack) (gp.trans gp0) (tp.trans tp0)
      (err.trans err0)
  refine ⟨before, t, run, ret, step, addr, savedRegs, no, heap, ?_, status⟩
  intro a n child parent
  exact (keep _ _ (clearSlots child parent)).trans (frame a n child parent)

/-- If the first length or payload is truncated, EvalScript returns
false and reports SCRIPT_ERR_BAD_OPCODE without any external calls. -/
theorem returns_malformed (prog : Program p m base sp guard canary r data stop (op :: tail))
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (bad : Script.Token.read op tail = none) :
    Returns p ⟨base, r, m⟩ (Failed 15 r m sp) := by
  obtain ⟨t, init, waiting, frame, reader, atEnd, view, saved, exit⟩ :=
    firstReader prog small
  exact Returns.prepend init
    (returns_malformedAt prog waiting.1 frame reader atEnd view exit prog.script.1 readable bad)

end BtcLean.Impl.ISA.RV64.Eval
