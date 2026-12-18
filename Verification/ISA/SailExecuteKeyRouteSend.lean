import SailExecuteKeyRouteCopy

/-!
  # The paired branch on the copied interface

  A non-nil tag saves the actual error interface and reaches the
  allocator trampoline. The nil arm passes the copied receiver
  to the verifier method.

  Checked claims:
  * Both calls preserve the loaded images and use the link
      belonging to the selected arm.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open EngineWitness (writable outside)
open EngineWitness.KeyHash (Routed RouteCode savedIssue_kept)
open Execute (callSigVerifier allocateIssue)

set_option maxRecDepth 65536

variable {signature : Script.Token} {z d r : State}

/-- The same copied result leads to the actual verifier or
the error allocation in both semantics. -/
theorem sendRecord (copy : EngineWitness.KeyHash.Copied signature d z) (code : RouteCode z.mem) :
    ∃ r, Routed z r ∧ Relation.ReflTransGen (PairedIn ram RouteImages) z r := by
  have ex : TextAccess routePolicy btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size :=
    member_access .handler code.handler.2.1
  have pc := copy.pc
  by_cases good : z.regs 13 = 0
  · rw [ite_eq_left good] at pc
    obtain ⟨r, path, entry, link, top, g, vm, mem⟩ :=
      callSigVerifier code.handler.1 ex copy.stack.1 good
    rw [← pc] at path
    obtain ⟨trace, paired⟩ := routeStep code path (by rw [entry]; decide)
    refine ⟨r, ⟨trace, mem.symm ▸ code, ?_⟩, paired⟩
    rw [ite_eq_left good]
    exact ⟨entry, link, top, g.trans copy.stack.2, vm, mem⟩
  rw [ite_eq_right good] at pc
  obtain ⟨r, path, entry, link, top, g, typ, mem⟩ :=
    allocateIssue code.handler.1 ex
      (outside (by decide) (by decide) code.handler.2.2.1 code.handler.2.2.2)
      code.allocJump.1 (member_access .allocate code.allocJump.2.1)
      (outside (by decide) (by decide) code.allocJump.2.2.1 code.allocJump.2.2.2)
      (writable (by decide) (by decide)) (by decide) copy.stack.1
  rw [← pc] at path
  have after := code.after (savedIssue_kept z)
  rw [← mem] at after
  obtain ⟨trace, paired⟩ := routeStep code path (by rw [entry]; decide)
  refine ⟨r, ⟨trace, after, ?_⟩, paired⟩
  rw [ite_eq_right good]
  exact ⟨⟨entry, link, top, g.trans copy.stack.2, typ, after.allocate.1, after.allocate.2.1,
    after.target.1, after.target.2.1, by rw [typ, after.info.size]; rfl⟩, mem⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.sendRecord

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
