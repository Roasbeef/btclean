import BtcLean.Impl.ISA.RV64.EvalPushFrame

/-!
  # Returning from EvalScript after the final numeric push

  The linked opcode dispatch need not know the destination of the final
  control transfer. The epilogue obtains it from the prologue's saves.
  The checked trace includes the two external requests and ends in a
  decoded return to that caller.

  Checked claims:
  * Dispatch, the serializer, the first stack insertion, the combined
    limit check, loop exit and epilogue execute in sequence.
  * The caller receives true and the exact stack element. Its live bytes
    survive outside the helper frames, two vectors and optional status.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r regs : Nat → Word}
  {m heap : Memory} {base low guard canary : Word} {n : Nat}
  {response : State → Option State}

/-- The caller gets its link and registers back, with a true result.
The stack object and its only element retain both fresh allocations.
The optional success store follows the two calls. -/
def Returned (p : Permissions) (live : Word → Prop) (low : Word)
    (r regs : Nat → Word) (heap : Memory) (n : Nat) (buf fresh : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧
  Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
  Output.Header t.mem (regs 9) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
  ∃ out, Preserved live low (regs 2 + 360) (regs 9) heap out ∧ t.mem = clearError (r 16) out

/-- From the dispatch of a final OP_1 through OP_16, with a null main
stack and balanced conditionals, EvalScript pushes the encoded number
and returns true to its caller. The only two external calls are to the
same allocator for one byte and one stack element. -/
theorem returns_push (pos : 0 < n) (bound : n ≤ 16)
    (frame : ExitFrame p m heap base (regs 2) guard canary r)
    (reserved : LiveExit live base (regs 2) (regs 9) (r 16))
    (gp : regs 3 = r 3) (tp : regs 4 = r 4) (err : regs 19 = r 16)
    (final : readLE heap (regs 2 + 208) 8 = regs 27)
    (balanced : readLE heap (regs 2 + 96) 8 = 0)
    (op : regs 11 = BitVec.ofNat 64 (80 + n))
    (tab : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch heap)
    (read : DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * (n + 1))) 4)
    (number : Number.Inputs p (serializerLive live low) heap
      (arguments regs (base + 1318 + 114) (regs 2 + 360) (BitVec.ofNat 64 n))
      (base + 1318 + -0x732) low guard canary)
    (safe : Stable live (base + 1318) low (regs 2 + 360) (regs 9) guard)
    (move : StackMove.Inputs p live heap
      (arguments regs (base + 1318 + 122) (regs 9) (regs 2 + 360))
      (base + 1318 + -0x1a28) (low + 32) guard canary)
    (empty : Output.Header heap (regs 9) 0 0 0)
    {site : Word}
    (first : FirstRuntime p (serializerLive live low) response (base + 1318) low regs heap site)
    (second : SecondRuntime p live response (base + 1318) low regs heap site)
    (entry : NumberEntry (base + 1318) site regs := by exact .inl rfl) :
    ∃ before after buf fresh,
      Both p live response (base + 1318) low buf fresh ⟨site, regs, heap⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      Returned p live low r regs heap n buf fresh after := by
  have fits : 1318 + 128 ≤ coreRV64EvalScript.size := by decide +kernel
  obtain ⟨code, exec⟩ :=
    executableWindow frame.image frame.exec handler_eq (by decide) (by decide) fits
  have span : Span live (base + 1318) handler.size := by
    rw [handler_eq]
    exact region_span reserved.image fits
  obtain ⟨⟨pc, rs, out⟩, buf, fresh, path, placed, _⟩ :=
    push pos bound op code exec tab read number span safe move empty first second entry
  obtain ⟨target, _, kept, byte, element, _, header, item, unchanged⟩ := placed
  dsimp only at target kept header item unchanged
  have limitPC : base + BitVec.ofNat 64 1318 + -858 = base + 460 := by
    rw [BitVec.add_assoc]
    rfl
  rw [limitPC] at target
  subst pc
  have top : regs 2 = low + 144 := number.stack
  have gap : DisjointRead (regs 9) 24 guard 8 := move.key.2.2.2.2.1
  have exit := transfer frame reserved top safe gap
    (path.mapped frame.image frame.exec reserved.image) unchanged
  obtain ⟨inv, factorRead⟩ := factor reserved safe move.inv.1 move.inv.2.1 unchanged
  have slot := unchanged.slot reserved top
  have endPc := (slot 208 (by decide) (by decide)).trans final
  have depth := (slot 96 (by decide) (by decide)).trans balanced
  have stk := kept 9 (by decide)
  have atEnd := endPc.trans (kept 27 (by decide)).symm
  have readable : Span p.readable (regs 9) 24 := move.stackVec.2.1
  have aligned : (regs 9).toNat % 8 = 0 := move.stackVec.2.2.2.1
  have installed : Output.Header out (rs 9) fresh (fresh + 24) (fresh + 24) := by
    rw [stk]
    exact header
  obtain ⟨before, after, run, ret, step, addr, saved, ok, mem⟩ :=
    returns_last (n := 1) exit (kept 2 (by decide)) ((kept 3 (by decide)).trans gp)
      ((kept 4 (by decide)).trans tp) ((kept 19 (by decide)).trans err)
      (stk.symm ▸ readable) (stk.symm ▸ aligned) inv factorRead installed.1 installed.2.1
      (by decide) atEnd depth
  obtain ⟨stack, holds⟩ := clearNumber pos bound reserved byte element header item
  exact ⟨before, after, buf, fresh, path.append run, ret, step, addr, saved, ok, byte, element,
    mem.symm ▸ stack, mem.symm ▸ holds, out, unchanged, mem⟩

end BtcLean.Impl.ISA.RV64.Eval.Numeric
