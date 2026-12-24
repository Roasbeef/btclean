import BtcLean.Impl.ISA.RV64.EvalZeroFirst
import BtcLean.Impl.ISA.RV64.EvalCopyReady

/-!
  # Dispatching the first empty push on RV64

  The original push opcode reaches the data path even for an explicit
  zero-length encoding. With the minimal-data check disabled, the linked
  helper receives the null vector and a null insertion position.

  Checked claims:
  * Every successful empty push through OP_PUSHDATA4 reaches the same
    copy entry with the cursor at the first unread byte.
  * The stack header, caller, saved frame and counters survive dispatch.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap saved : Memory} {r regs : Nat → Word}
  {sp base guard canary data stop : Word}

private theorem copyInputs (h : Inputs p live m r base sp guard canary)
    (run : CheckedTrace p ⟨base, r, m⟩ ⟨base + -0x4b752, regs, heap⟩)
    (frame : AfterRead r m heap sp) (exit : ExitFrame p saved heap base sp guard canary r)
    (top : regs 2 = sp) (link : regs 1 = base + 1376) (dst : regs 10 = r 10)
    (point : regs 11 = 0) (src : regs 12 = sp + 312) :
    StackCopy.Inputs p live heap regs (base + -0x4b752) (sp + -112) guard canary := by
  have b := h.copy
  obtain ⟨_, ptr, _, _, _, value, _⟩ := exit.check
  refine ⟨⟨b.code.span, b.code.apart, run.mapped b.code.mapped b.exec.2⟩,
    ⟨b.alloc.span, b.alloc.apart, run.mapped b.alloc.mapped b.entry.2⟩,
    b.exec, b.entry, top.trans b.stack, b.aligned, ?_, b.frame, b.read, b.write,
    ⟨b.cell.1, ?_, b.cell.2.2⟩,
    ⟨Numeric.mappedAfterRead frame b.inv.2.2 h.inv b.inv.1, b.inv.2⟩,
    ⟨Numeric.mappedAfterRead frame b.maximum.2.2 h.maximum b.maximum.1, b.maximum.2⟩,
    ?_, point, ?_, ?_⟩
  · rw [link]
    exact b.link
  · simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    exact ptr
  · rw [dst]
    exact b.stackVec
  · rw [src, dst]
    exact b.source
  · rw [dst]
    exact ⟨b.key.1, b.key.2.1, value, b.key.2.2.2⟩

/-- The checked copy entry receives the original null header and reader
after consuming exactly the bytes of the first empty push. -/
theorem readyZeroLength {op : UInt8} {tail rest : List UInt8}
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (env : Inputs p live m r base sp guard canary) (off : r 12 &&& 64 = 0)
    (readable : Span p.readable data (op :: tail).length)
    (small : (op :: tail).length ≤ 10000) (bound : op.toNat ≤ 78)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, rest)) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      ReadyAt p live m r base sp guard canary (data + word (Script.Token.mk op []).byteSize) t ∧
      t.regs 18 = r 11 ∧ t.regs 22 = 0 ∧ t.regs 23 = 0 ∧ t.regs 27 = stop ∧
      References t.mem sp ∧ readLE t.mem (sp + 72) 8 = 0 ∧
      readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧ Output.Header t.mem (sp + 312) 0 0 0 ∧
      Constants r sp data t.mem) := by
  obtain ⟨⟨pc, rs, mem⟩, run, site, ⟨top, gp, tp, stack, obj, err⟩, ok, ver, index, active,
      last, refs, depth, count, minimal, cursor, opcode, vec, mask, frame, saved,
      exit⟩ :=
    firstZeroLength prog readable small parse
  dsimp only at site top gp tp stack obj err ok ver index active last refs depth count minimal
  dsimp only at cursor opcode vec frame exit
  subst pc
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have empty : Output.Header mem (r 10) 0 0 0 := env.empty.after
    (fun i => Numeric.fieldAfterRead frame env.copy.stackVec.2.2.2.2
      ⟨env.reserved.away.flip, env.separate⟩ i 8)
  have tail : readLE mem (sp + 320) 8 = 0 := by
    have h := vec.2.1
    rw [BitVec.add_assoc] at h
    exact h
  have size : (readLE mem (rs 2 + 320) 8 - readLE mem (rs 2 + 312) 8).toNat ≤ 520 := by
    rw [top, tail, vec.1]
    decide
  obtain ⟨⟨pc, mid, heap⟩, route, dest, _, _, same, keep⟩ :=
    afterRead (n := op.toNat) mapped (top.symm ▸ exit.access) (top.symm ▸ exit.aligned)
      ok ver active size (by rw [top]; exact opcode) (by omega) ex
  dsimp only at dest same keep
  rw [ite_eq_right (by omega)] at dest
  subst pc heap
  have cur := (keep 2 (by decide)).trans top
  have stk := (keep 9 (by decide)).trans stack
  obtain ⟨⟨pc, rs', out⟩, invoke, dest, link, dst, pos, src, same, held⟩ :=
    callCopy (r := mid) mapped (cur.symm ▸ exit.access) (cur.symm ▸ exit.aligned)
      (by rw [stk]; exact env.copy.stackVec.2.1) (by rw [stk]; exact env.copy.stackVec.2.2.2.1)
      (stk.symm ▸ empty) (cur.symm ▸ refs) (cur.symm ▸ minimal.trans off) ex
  dsimp only at dest link dst pos src same held
  subst pc out
  have all := (run.trans route).trans invoke
  have arg := dst.trans stk
  have start := (held 2 (by decide)).trans cur
  have atEnd := (held 27 (by decide)).trans ((keep 27 (by decide)).trans last)
  rw [cur] at src
  refine ⟨_, all, ⟨rfl, link, start, ?_, ?_, (held _ (by decide)).trans stk, arg, ?_,
    cursor, depth, ?_, empty, copyInputs env all frame exit start link arg pos src,
    frame, saved, exit⟩, ?_, ?_, ?_, atEnd, refs, count, minimal, vec, mask⟩
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans gp)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans tp)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans err)
  · dsimp only
    rw [src, vec.1, vec.2.1]
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans obj)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans ver)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans index)

end BtcLean.Impl.ISA.RV64.Eval.Copy
