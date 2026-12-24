import BtcLean.Impl.ISA.RV64.EvalConstants
import BtcLean.Impl.ISA.RV64.EvalZeroReader
import BtcLean.Impl.ISA.RV64.EvalPayloadFrame

/-!
  # A zero-length first token at the RV64 dispatch test

  The prologue initializes the cursor and vector from the represented
  script. A successful reader call leaves the header empty even if it
  consumed one, two or four length bytes.

  Checked claims:
  * The first dispatch sees the original opcode, the complete cursor
    advance and an empty vector.
  * The checked trace preserves the saved frame and the initial counters.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp data stop guard canary : Word} {r : Nat → Word} {m : Memory}
  {p : Permissions} {op : UInt8} {tail rest : List UInt8}

/-- The first zero-length token returns to the active dispatch test with
its full encoded width consumed and the caller's frame intact. -/
theorem firstZeroLength (prog : Program p m base sp guard canary r data stop (op :: tail))
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, rest)) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 400 ∧ Live r sp t.regs ∧ t.regs 10 = 1 ∧ t.regs 22 = 0 ∧
      t.regs 23 = 0 ∧ t.regs 24 = -1 ∧ t.regs 27 = stop ∧ References t.mem sp ∧
      readLE t.mem (sp + 96) 8 = 0 ∧ readLE t.mem (sp + 72) 8 = 0 ∧
      readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧
      readLE t.mem (sp + 208) 8 = data + word (Script.Token.mk op []).byteSize ∧
      readLE t.mem (sp + 204) 4 = word op.toNat ∧ Output.Header t.mem (sp + 312) 0 0 0 ∧
      Constants r sp data t.mem ∧ AfterRead r m t.mem sp ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r) := by
  obtain ⟨⟨pc, rs, mem⟩, init, ⟨waiting, _, args⟩, frame, reader, atEnd, view, saved, exit⟩ :=
    firstReader prog small true
  obtain ⟨atLoop, live, ver, position, active, last, refs, depth, count, minimal,
    cursor, empty, _, _⟩ := waiting.1
  dsimp only at atLoop live ver position active last refs depth count minimal cursor
  dsimp only at empty frame reader atEnd view exit args
  subst pc
  have stack := live.1
  have script := live.2.2.2.2.1
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at code fetch
  obtain ⟨t, path, site, restored, keep, ok, opcode, next, vec⟩ :=
    readZeroLength (r := rs) code (stack.symm ▸ prog.access) (stack.symm ▸ prog.write)
      (stack.symm ▸ prog.aligned) (stack.symm ▸ refs) (by rw [script, last]; exact atEnd)
      (script.symm ▸ prog.size) (script.symm ▸ prog.ptr) ⟨exit.exec.1, fetch⟩
      (stack.symm ▸ reader) (last.symm ▸ view) (stack.symm ▸ cursor) (stack.symm ▸ prog.script.1)
      (stack.symm ▸ prog.check.2.2.2.2.2.2.1) readable parse (stack.symm ▸ empty)
  rw [stack] at keep opcode next vec
  have kept : Payload.Kept p.readable sp mem t.mem := fun a n h => keep a n h.2.2.1
  have same := kept.slot prog.access
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte] at restored
  obtain ⟨_, top, gp, tp, _, stk, obj, err, _, _, version, index, flag, _, _, endReg⟩ := restored
  obtain ⟨_, gp0, tp0, stk0, _, err0⟩ := live
  exact ⟨t, init.trans path, site,
    ⟨top.trans stack, gp.trans gp0, tp.trans tp0, stk.trans stk0, obj.trans script,
      err.trans err0⟩, ok, version.trans ver, index.trans position, flag.trans active,
    endReg.trans last, kept.refs prog.access refs,
    (same _ (by decide) (by decide) (by decide)).trans depth,
    (same _ (by decide) (by decide) (by decide)).trans count,
    (same _ (by decide) (by decide) (by decide)).trans minimal, next, opcode, vec,
    ⟨(same _ (by decide) (by decide) (by decide)).trans waiting.2, args.after
      ⟨same _ (by decide) (by decide) (by decide), same _ (by decide) (by decide) (by decide),
        same _ (by decide) (by decide) (by decide), same _ (by decide) (by decide) (by decide)⟩⟩,
    fun a n low high => (keep _ _ (clearSlots low high)).trans (frame a n low high), saved,
    exit.afterReader keep reader.cell.2.2 reader.key.2 (path.mapped exit.image exit.exec.2)⟩

end BtcLean.Impl.ISA.RV64.Eval
