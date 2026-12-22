import BtcLean.Impl.ISA.RV64.EngineWitnessDerHandler
import BtcLean.Impl.ISA.RV64.EngineWitnessSigLeave

/-!
  # The RV64 CHECKSIG error at the Step continuation

  A positive type match exits without publishing another stack item.
  Both enclosing epilogues forward the two words from the original
  CHECKSIG return while preserving Step's own saved slots.

  Checked claims:
  * The checked typed-error path reaches exactly the linked Step caller.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open TokenizerImages

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}
  {fault : DerFailure} {d q r c p e y result final : State} {scratch temp : Memory}
  {sig h : List UInt8}

/-- The dispatcher and executeOpcode forward the actual two words from
the typed error and restore Step with all higher links in place. -/
theorem DerHandler.step {init : Nat → Word} (returned : DerHandler m fault a p y)
    (call : CheckSigCallFrom m init sig h signature key s a)
    (dispatch : Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess permissions btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (method : Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess permissions btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)) :
    ∃ result, EqualReturns y result := by
  have code := dispatch.after returned.kept
  have outer := method.after returned.kept
  have saved := call.2.1.2.2.links
  have inner := returned.outer.trans saved.1
  have outerLink := (returned.higher.read (dispatchBase old + 104) 8 (by decide)
    (by decide) (by decide)).trans saved.2
  obtain ⟨d, x, first, ret, step, caller, ptr, tg, same, left, right⟩ :=
    leaveSigDispatch code.1 code.2.1 returned.top inner (by decide)
      ⟨by decide, readable (by decide)⟩
  rw [← returned.pc] at first
  obtain ⟨fin, z, last, endAt, exit, resume, top, g, mem, tag, obj⟩ :=
    leaveOpcode (r := x.regs) (m := x.mem) (sp := dispatchBase old + 104)
      (same.symm ▸ outer.1) outer.2.1 ptr (same.symm ▸ outerLink)
      (by decide) ⟨by decide, readable (by decide)⟩
  rw [← caller] at last
  refine ⟨z, ⟨x, ⟨d, x, first, ret, step, rfl⟩, caller, fin, z, last, endAt, exit, rfl⟩,
    resume, top, g.trans (tg.trans returned.abi), mem.trans same, tag.trans left,
    obj.trans right, ?_⟩
  rw [mem, same]
  simp (disch := decide) only [SavedCalls, returned.higher.read]
  exact call.2.1.2.2.calls

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
