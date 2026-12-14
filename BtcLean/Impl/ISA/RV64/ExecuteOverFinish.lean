import BtcLean.Impl.ISA.RV64.ExecuteOverBox
import BtcLean.Impl.ISA.RV64.ExecuteOverReturn
import BtcLean.Impl.ISA.RV64.ExecuteFalse

/-!
  # RV64 btcd Execute returns error 15

  Neither the alternate stack drop nor the final condition check
  runs after an error from the opcode method.

  Checked claims:
  * The linked method, Step, loop and public wrapper return the
    copied error to the original caller. The last checked instruction
    is the return from Execute.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair script cap main alt ra g : Word} {s t start : State} {pk : List UInt8}
  {respond : State → Option State} {k n : Nat}

/-- The caller sees the concrete interface table, a nonnull copy
of error 15, the final engine fields and the original live reads. -/
def OverRejected (live : Word → Prop) (m : Memory) (old vm ra g : Word)
    (verdict : Bool) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 2 = old + 200 ∧ t.regs 27 = g ∧
  t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 11) 15 0x5a5886 35 ∧ OverFields t.mem vm ∧
  Preserved live old 296 m t.mem ∧ (t.regs 10 == 0) = verdict

/-- The four linked returns preserve the converted operation count
error and restore the original stack pointer and caller PC. -/
theorem OverCopy.finish (copy : OverCopy live m old vm ra g t)
    (images : Images p live old m)
    (code : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (drop : DropImages p live old m) (frame : DispatchStack p live old vm main)
    (read : Span p.readable (base old) 296) (aligned : (base old).toNat % 8 = 0)
    (even : ra &&& ~~~1 = ra) : Returns p t (OverRejected live m old vm ra g false) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, nz, err, links, fields, kept⟩ := copy
  dsimp only at addr top thread nz err links fields kept
  subst pc
  have opcode := code.after kept
  have method := images.method.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  have itab := drop.table.after kept
  have access : DataAccess p.readable (opcodeBase old) 8 := by
    rw [← dispatch_top]
    exact Spend.rvSlot frame.read frame.aligned (by decide) (by decide) (by decide)
  obtain ⟨_, ⟨pc, a, heap⟩, call, _, ret, dest, stack, tg, mem, table, value⟩ :=
    leaveOver opcode.1 opcode.2.1 top links.1 (by decide) access
  dsimp only at dest stack tg mem table value
  subst pc heap
  rw [opcode_top] at stack
  have link : DataAccess p.readable (base old) 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  obtain ⟨_, ⟨pc, b, heap⟩, step, _, exit, toLoop, sp, g, same, tab, obj⟩ :=
    leaveStepError method.1 method.2.1 table stack (by simpa using links.2.1) (by decide) link
  dsimp only at toLoop sp g same tab obj
  subst pc heap
  obtain ⟨_, ⟨pc, c, heap⟩, run, _, last, back, sp', g', same, errTab, errData⟩ :=
    leaveLoopError loop.1 loop.2.1 tab sp links.2.2.1 (by decide)
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  dsimp only at back sp' g' same errTab errData
  subst pc heap
  rw [BitVec.add_assoc] at sp'
  obtain ⟨before, u, tail, decoded, finalStep, pc, rsp, goroutine, endMem, typ, data⟩ :=
    leaveWrapper wrapper.1 wrapper.2.1 sp' links.2.2.2 even
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  have result : u.regs 10 = btcdRV64ErrorITabBase := typ.trans errTab
  have ptr : u.regs 11 = rs 10 := data.trans (errData.trans (obj.trans value))
  rw [BitVec.add_assoc, show (256 : Word) + 24 + 16 = 296 from rfl, caller] at rsp
  have path := (call.tail ret).trans ((step.tail exit).trans ((run.tail last).trans tail))
  refine ⟨before, u, path, decoded, finalStep, pc, rsp,
    goroutine.trans (g'.trans (g.trans (tg.trans thread))), result, ?_⟩
  rw [endMem, ptr, result]
  exact ⟨nz, itab.1, err, fields, kept, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
