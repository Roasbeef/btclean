import BtcLean.Impl.ISA.RV64.EvalAfterRead
import BtcLean.Impl.ISA.RV64.EvalPushReturn

/-!
  # From the RV64 token reader's return to the interpreter's return

  The base-version loop enters the table with a2 already holding the
  extended opcode. The helper calls use the same frame and stack object
  as before the dispatch. Relate both allocator requests to this earlier PC.

  Checked claims:
  * The linked interpreter reaches the later dispatch entry with both
    copies of the opcode read from the reader's four-byte output.
  * The final small-number token leaves an encoded item on the stack
    through interpreter return.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r regs : Nat → Word} {s t u : State}
  {m heap : Memory} {base low guard canary buf fresh : Word} {n : Nat}
  {response : State → Option State}

/-- A checked prefix leaves the recorded allocation request unchanged. -/
theorem ViaNew.prepend {entry link sp size ptr : Word}
    (via : ViaNew p live response entry link sp size ptr t u)
    (run : CheckedTrace p s t) : ViaNew p live response entry link sp size ptr s u := by
  obtain ⟨call, back, path, pc, mapped, ex, top, ret, arg, reply, resume, result, rest⟩ := via
  exact ⟨call, back, run.trans path, pc, mapped, ex, top, ret, arg, reply, resume, result, rest⟩

/-- Both allocations can follow a checked prefix with no runtime calls. -/
theorem Both.prepend (via : Both p live response base low buf fresh t u)
    (run : CheckedTrace p s t) : Both p live response base low buf fresh s u := by
  obtain ⟨mid, first, second⟩ := via
  exact ⟨mid, first.prepend run, second⟩

private theorem inputs {rs : Nat → Word}
    (h : StackMove.Inputs p live heap regs base low guard canary)
    (link : rs 1 = regs 1) (sp : rs 2 = regs 2)
    (dst : rs 10 = regs 10) (src : rs 11 = regs 11) :
    StackMove.Inputs p live heap rs base low guard canary := by
  refine ⟨h.code, h.alloc, h.exec, h.entry, sp.trans h.stack, h.aligned, ?_, h.frame, h.read,
    h.write, h.cell, h.inv, h.maximum, ?_, ?_, ?_⟩
  · rw [link]
    exact h.link
  · rw [dst, src]
    exact h.stackVec
  · rw [src]
    exact h.source
  · rw [dst, src]
    exact h.key

/-- A successful read of a final OP_1 through OP_16 on the active
base-version path leads to a finite return with the exact stack item.
The two allocator contracts start at the reader's return PC. -/
theorem returns_afterRead (pos : 0 < n) (bound : n ≤ 16)
    (frame : ExitFrame p m heap base (regs 2) guard canary r)
    (reserved : LiveExit live base (regs 2) (regs 9) (r 16))
    (gp : regs 3 = r 3) (tp : regs 4 = r 4) (err : regs 19 = r 16)
    (final : readLE heap (regs 2 + 208) 8 = regs 27)
    (balanced : readLE heap (regs 2 + 96) 8 = 0)
    (success : regs 10 = 1) (version : regs 22 = 0) (active : regs 24 = -1)
    (op : readLE heap (regs 2 + 204) 4 = BitVec.ofNat 64 (80 + n))
    (noData : readLE heap (regs 2 + 320) 8 = 0)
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
    (first : FirstRuntime p (serializerLive live low) response (base + 1318) low regs heap
      (base + 400))
    (second : SecondRuntime p live response (base + 1318) low regs heap (base + 400)) :
    ∃ before after buf fresh,
      Both p live response (base + 1318) low buf fresh ⟨base + 400, regs, heap⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      Returned p live low r regs heap n buf fresh after := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped frame.image 0 1408
  have fetch := region_span frame.exec.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have size : (readLE heap (regs 2 + 320) 8 - readLE heap (regs 2 + 312) 8).toNat ≤ 520 := by
    rw [frame.empty, noData]
    decide
  obtain ⟨⟨pc, rs, out⟩, run, addr, op1, op2, same, keep⟩ :=
    afterRead mapped frame.access frame.aligned success version active size op (by omega)
      ⟨frame.exec.1, fetch⟩
  dsimp only at addr op1 op2 same keep
  rw [ite_eq_left (by omega)] at addr
  subst pc out
  have site : NumberEntry (base + 1318) (base + 1322) rs :=
    .inr ⟨by rw [BitVec.add_assoc]; rfl, op2.trans op1.symm⟩
  have sp := keep 2 (by decide)
  have stack := keep 9 (by decide)
  have one : FirstRuntime p (serializerLive live low) response (base + 1318) low rs heap
      (base + 1322) := by
    intro args path ret top dst
    rw [sp] at top dst
    exact first args (run.trans path) ret top dst
  have two : SecondRuntime p live response (base + 1318) low rs heap (base + 1322) := by
    intro buf args mem path byte ret top dst src
    rw [sp] at top src
    rw [stack] at dst
    exact second buf args mem (path.prepend run) byte ret top dst src
  have current := returns_push pos bound (regs := rs)
    (sp.symm ▸ frame) (by rw [sp, stack]; exact reserved)
    ((keep 3 (by decide)).trans gp) ((keep 4 (by decide)).trans tp)
    ((keep 19 (by decide)).trans err) (by rw [sp, keep 27 (by decide)]; exact final)
    (by rw [sp]; exact balanced) op1 tab read
    (numberInputs number rfl sp (congrArg (· + 360) sp))
    (by rw [sp, stack]; exact safe)
    (inputs move rfl sp stack (congrArg (· + 360) sp))
    (by rw [stack]; exact empty) one two site
  obtain ⟨before, after, byte, element, path, ret, step, result⟩ := current
  refine ⟨before, after, byte, element, path.prepend run, ret, step, ?_⟩
  simpa only [Returned, sp, stack] using result

end BtcLean.Impl.ISA.RV64.Eval.Numeric
