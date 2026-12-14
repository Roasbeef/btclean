import BtcLean.Impl.ISA.RV64.ExecuteDepthBox
import BtcLean.Impl.ISA.RV64.ExecuteFalse

/-!
  # RV64 btcd Execute returns the stack-size error

  The loop propagates a nonnil Step error immediately. No alternate
  stack drop or final condition check is needed.

  Checked claims:
  * The three checked returns preserve error 16, its message header
    and the exact engine cursor and depth for the original caller.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {prior tokens : List Script.Token}

/-- Execute's caller sees the nonzero error table and a pointer
to the copied stack-size error. Its nil test gives the verdict. -/
def DepthRejected (live : Word → Prop) (m : Memory) (old vm main ra g : Word)
    (size : Nat) (verdict : Bool) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 2 = old + 200 ∧ t.regs 27 = g ∧
  t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
  Spend.ErrorAt t.mem (t.regs 11) 16 0x5a8a0e 38 ∧ DepthFields t.mem vm main size ∧
  Preserved live old 296 m t.mem ∧ (t.regs 10 == 0) = verdict

/-- Step, the loop and the public wrapper return the converted
stack-size error with the original stack pointer and caller PC. -/
theorem DepthCopy.finish (copy : DepthCopy live m old vm main ra g n t)
    (images : Images p live old m) (box : DepthImages p live old m)
    (read : Span p.readable (base old) 296) (aligned : (base old).toNat % 8 = 0)
    (even : ra &&& ~~~1 = ra) : Returns p t (DepthRejected live m old vm main ra g n false) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, nz, err, links, fields, kept⟩ := copy
  dsimp only at addr top thread nz err links fields kept
  subst pc
  have method := images.method.after kept
  have loop := images.loop.after kept
  have wrapper := images.wrapper.after kept
  have itab := box.table.after kept
  have link : DataAccess p.readable (base old) 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  obtain ⟨_, ⟨pc, b, heap⟩, step, _, exit, toLoop, sp, g, same, _, tab, obj⟩ :=
    leaveDepthError method.1 method.2.1 top links.1 (by decide) link
  dsimp only at toLoop sp g same tab obj
  subst pc heap
  obtain ⟨_, ⟨pc, c, heap⟩, run, _, last, back, sp', g', same, errTab, errData⟩ :=
    leaveLoopError loop.1 loop.2.1 tab sp links.2.1 (by decide)
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  dsimp only at back sp' g' same errTab errData
  subst pc heap
  rw [BitVec.add_assoc] at sp'
  obtain ⟨before, u, tail, decoded, finalStep, pc, rsp, goroutine, endMem, typ, data⟩ :=
    leaveWrapper wrapper.1 wrapper.2.1 sp' links.2.2 even
      (Spend.rvSlot read aligned (by decide) (by decide) (by decide))
  have result : u.regs 10 = btcdRV64ErrorITabBase := typ.trans errTab
  have ptr : u.regs 11 = rs 10 := data.trans (errData.trans obj)
  rw [BitVec.add_assoc, show (256 : Word) + 24 + 16 = 296 from rfl, caller] at rsp
  have path := (step.tail exit).trans ((run.tail last).trans tail)
  refine ⟨before, u, path, decoded, finalStep, pc, rsp,
    goroutine.trans (g'.trans (g.trans thread)), result, ?_⟩
  rw [endMem, ptr, result]
  exact ⟨nz, itab.1, err, fields, kept, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
