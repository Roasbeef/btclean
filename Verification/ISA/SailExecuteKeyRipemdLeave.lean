import SailExecuteKeyRipemdOrigin

/-!
  # Three paired returns from HASH160 to Step

  Each epilogue uses its own mapped code and the link kept by the
  preceding invocation. The checked and Sail paths share both
  intermediate caller states.

  Checked claims:
  * The handler returns to the dispatcher, then to executeOpcode
    and Step. All three returns retire in Sail.
  * The charged stack and memory survive with a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions)
open PushFixture (ram below)
open EngineWitness.KeyHash (PlacedHash PublishedStack HashReturns)
open Execute (dispatchBase)

set_option maxRecDepth 65536

variable {m : Memory} {sig : List UInt8} {signature key : Script.Token} {b c z : State}

/-- Only dispatchOpcode provides bytes in the dispatcher epilogue. -/
abbrev dispatchText : Permissions :=
  withinText ram btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size

/-- Only executeOpcode provides bytes in the final epilogue. -/
abbrev opcodeText : Permissions :=
  withinText ram btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size

/-- Three consecutive checked and paired returns use the same
links, preserve all memory and report success to Step. -/
def HashExits (c z : State) : Prop :=
  (∃ x y, Returns permissions c (· = x) ∧
    PairedReturn ram btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 c (· = x) ∧
    x.pc = btcdRV64DispatchOpcodeBase + 2710 ∧ Returns permissions x (· = y) ∧
    PairedReturn ram btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode x (· = y) ∧
    y.pc = btcdRV64ExecuteOpcodeBase + 690 ∧ Returns permissions y (· = z) ∧
    PairedReturn ram btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode y (· = z)) ∧
  z.pc = btcdRV64EngineStepBase + 214 ∧ z.regs 2 = Execute.base old ∧
    z.regs 27 = 0x6000 ∧ z.regs 10 = 0 ∧ z.regs 11 = 0 ∧ z.mem = c.mem

/-- Dropping the Sail evidence leaves the same three checked
returns and the complete original client postcondition. -/
theorem HashExits.client (path : HashExits c z) : HashReturns c z := by
  obtain ⟨⟨x, y, first, _, link, second, _, caller, last, _⟩, result⟩ := path
  exact ⟨⟨x, y, first, link, second, caller, last⟩, result⟩

/-- The published stack and actual Step link let all three
epilogues return with no change to the three operand slots. -/
theorem exitHash (place : PlacedHash b c)
    (stack : PublishedStack m c.mem sig signature key)
    (handler : NewEngine.Loaded live old m btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size))
    (dispatch : NewEngine.Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (method : NewEngine.Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (saved : readLE c.mem (dispatchBase old + 104) 8 = btcdRV64EngineStepBase + 214) :
    ∃ result, HashExits c result := by
  have code := handler.after stack.kept
  have jump := dispatch.after stack.kept
  have outer := method.after stack.kept
  obtain ⟨_, pc, sp, thread, _⟩ := place
  obtain ⟨a, x, run, ret, step, link, rsp, tp, mem, left, right⟩ :=
    Execute.leaveHashHandler (p := handlerText) code.1 (restricted code.2.1) sp stack.links.1
      (by decide) ⟨by decide, below (by decide)⟩
  rw [← pc] at run
  obtain ⟨d, y, again, back, next, caller, ptr, tg, same, nil, val⟩ :=
    Execute.leaveHashDispatch (p := dispatchText)
      (r := x.regs) (m := x.mem) (sp := dispatchBase old)
      (mem.symm ▸ jump.1) (restricted jump.2.1) rsp (mem.symm ▸ stack.links.2.1)
      (by decide) ⟨by decide, below (by decide)⟩
  rw [← link] at again
  have unchanged := same.trans mem
  obtain ⟨e, z, last, endAt, done, resume, top, g, endMem, z₀, z₁⟩ :=
    Execute.leaveOpcode (p := opcodeText)
      (r := y.regs) (m := y.mem) (sp := dispatchBase old + 104)
      (unchanged.symm ▸ outer.1) (restricted outer.2.1) ptr (unchanged.symm ▸ saved)
      (by decide) ⟨by decide, below (by decide)⟩
  rw [← caller] at last
  obtain ⟨_, dis⟩ := execute_fetches .dispatch
  obtain ⟨_, op⟩ := execute_fetches .opcode
  obtain ⟨one, first⟩ := returnPair (s := c) (t := x) handlerFetches code.2.1 code.1
    ⟨a, x, run, ret, step, rfl⟩
  obtain ⟨two, second⟩ := returnPair (s := x) (t := y) dis jump.2.1 (mem.symm ▸ jump.1)
    ⟨d, y, again, back, next, rfl⟩
  obtain ⟨three, third⟩ :=
    returnPair (s := y) (t := z) op outer.2.1 (unchanged.symm ▸ outer.1)
    ⟨e, z, last, endAt, done, rfl⟩
  exact ⟨z, ⟨x, y, one, first, link, two, second, caller, three, third⟩, resume, top,
    g.trans (tg.trans (tp.trans thread)), z₀.trans (nil.trans left), z₁.trans (val.trans right),
    endMem.trans unchanged⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.HashExits.client
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.exitHash

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
