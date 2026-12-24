import BtcLean.Impl.ISA.RV64.EvalConstants
import BtcLean.Impl.ISA.RV64.EvalPayloadFrame

/-!
  # A first push with data from the RV64 interpreter entry

  Initialization leaves the main script and reader code available.
  The returned data vector owns the fresh allocation. The save area
  and guard remain separate from this vector.

  Checked claims:
  * The original script supplies the opcode, payload and cursor.
  * Exactly one reached allocation returns the data pointer.
  * The interpreter remains active at the result test with the
    original counters and the three stored reference addresses.
  * The pre-call exit frame and live-read guarantee survive as
    evidence for the subsequent stack copy and eventual release.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory} {response : State → Option State}
  {base sp guard canary data stop : Word} {op : UInt8} {tail rest : List UInt8}
  {token : Script.Token} {r : Nat → Word}

/-- The state after a successful first token with nonempty data. The
saved view of the interpreter predates the allocation. In the current
memory the data vector points at the actual allocation. -/
def Decoded (p : Permissions) (live : Word → Prop) (base sp guard canary data stop ptr : Word)
    (token : Script.Token) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 400 ∧ Live r sp t.regs ∧ t.regs 10 = 1 ∧ t.regs 22 = 0 ∧
  t.regs 23 = 0 ∧ t.regs 24 = -1 ∧ t.regs 27 = stop ∧ References t.mem sp ∧
  readLE t.mem (sp + 96) 8 = 0 ∧ readLE t.mem (sp + 72) 8 = 0 ∧
  readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧
  readLE t.mem (sp + 208) 8 = data + word token.byteSize ∧
  readLE t.mem (sp + 204) 4 = word token.opcode.toNat ∧
  Heap.Fresh live p.readable p.writable 0 0 ptr token.data.length ∧
  Output.Holds t.mem (sp + 312) ptr (ptr + word token.data.length) token.data ∧
  ∃ heap saved, AfterRead r m heap sp ∧ ExitFrame p saved heap base sp guard canary r ∧
    Kept live sp heap t.mem ∧ Constants r sp data t.mem ∧ t.regs 21 = 0

/-- From a represented base script within the size limit, the first
nonempty push reaches the result test with all its bytes in the new
buffer and the original execution counters. -/
theorem first (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m base sp guard data (op :: tail).length)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000)
    (parse : Script.Token.read op tail = some (token, rest)) (pos : 0 < token.data.length)
    (runtime : Runtime p live response base sp ⟨base, r, m⟩) :
    ∃ ptr t, Allocated p live response base sp ptr token.data.length ⟨base, r, m⟩ t ∧
      Decoded p live base sp guard canary data stop ptr token r m t := by
  obtain ⟨⟨pc, rs, mem⟩, init, ⟨waiting, zero, slots⟩, frame, reader, atEnd, view, saved, exit⟩ :=
    firstReader prog small true
  obtain ⟨atLoop, liveRegs, ver, position, active, last, refs, depth, countReg, minimal,
    cursor, empty, _, _⟩ := waiting.1
  dsimp only at atLoop liveRegs ver position active last refs depth countReg minimal cursor
  dsimp only at empty frame reader atEnd view exit
  subst pc
  have stack := liveRegs.1
  have script := liveRegs.2.2.2.2.1
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at code fetch
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have current := env.after init
  obtain ⟨ptr, t, path, site, restored, keep, ok, opcode, next, alloc, vec⟩ :=
    read (r := rs) code (stack.symm ▸ prog.access) (stack.symm ▸ prog.write)
      (stack.symm ▸ prog.aligned) (stack.symm ▸ refs) (by rw [script, last]; exact atEnd)
      (script.symm ▸ prog.size) (script.symm ▸ prog.ptr) ex
      (stack.symm ▸ reader) (last.symm ▸ view) (stack.symm ▸ cursor) (stack.symm ▸ prog.script.1)
      (stack.symm ▸ prog.check.2.2.2.2.2.2.1) readable parse pos (stack.symm ▸ empty)
      (stack.symm ▸ current) (by
        rw [stack]
        intro s run
        exact runtime s (init.reaches.trans run))
  rw [stack] at path keep opcode next vec
  have kept : Kept live sp mem t.mem := keep
  have same := kept.slot env.caller
  simp (config := { decide := true }) only [GetOp.Restored, put_apply, ↓reduceIte] at restored
  obtain ⟨_, top, gp, tp, _, stk, obj, err, _, base', version, index, flag, _, _,
    endReg⟩ := restored
  obtain ⟨_, gp0, tp0, stk0, _, err0⟩ := liveRegs
  unfold Allocated at path
  exact ⟨ptr, t, path.prepend init, site,
    ⟨top.trans stack, gp.trans gp0, tp.trans tp0, stk.trans stk0, obj.trans script,
      err.trans err0⟩, ok, version.trans ver, index.trans position, flag.trans active,
    endReg.trans last, kept.refs env.caller refs,
    (same _ (by decide) (by decide) (by decide)).trans depth,
    (same _ (by decide) (by decide) (by decide)).trans countReg,
    (same _ (by decide) (by decide) (by decide)).trans minimal,
    next, opcode, alloc, vec, mem, saved, frame, exit, kept,
    Constants.after ⟨waiting.2, slots⟩ (same _ (by decide) (by decide) (by decide))
      ⟨same _ (by decide) (by decide) (by decide), same _ (by decide) (by decide) (by decide),
        same _ (by decide) (by decide) (by decide), same _ (by decide) (by decide) (by decide)⟩,
    base'.trans zero⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
