import SailExecuteKeyRouteText

/-!
  # Both copies of the returned verifier

  The handler moves each of the 36 words twice before inspecting
  the returned error interface. It reloads the original engine
  and length from the same frame.

  Checked claims:
  * The two loops carry the tag and object to their linked test
      on the same selected signature.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram below)
open EngineWitness (writable outside)
open EngineWitness.KeyHash (checkSigSP ParserEntry ParseReturned VerifierSelected VerifierRecord
  RouteCode verifierMoves verifierMoves_saved)
open Execute (moveVerifier inspectInterface)

set_option maxRecDepth 65536

variable {m : Memory} {body : TxBody} {i : Nat} {sig h : List UInt8}
  {signature key : Script.Token} {a s t u w y b d : State} {method : UInt8}

/-- The measured moves and interface test run under both models
and keep the actual saved caller and returned error words. -/
theorem copyRecord (built : EngineWitness.KeyHash.Constructed b d) (back : VerifierRecord t w y b)
    (choice : VerifierSelected t w y) (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t)
    (code : RouteCode d.mem) :
    ∃ out, EngineWitness.KeyHash.Copied signature d out ∧
      Relation.ReflTransGen (PairedIn ram RouteImages) d out := by
  obtain ⟨vm, n, g⟩ := built.savedCaller back choice run entry
  obtain ⟨image, access, span, gap⟩ := code.handler
  have ex : TextAccess routePolicy btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size :=
    member_access .handler access
  have safe : DisjointRead checkSigSP 1104 btcdRV64OpcodeCheckSigBase
      btcdRV64OpcodeCheckSig.size := outside (by decide) (by decide) span gap
  have read : Span routePolicy.readable checkSigSP 1104 := below (by decide)
  have write : Span routePolicy.writable checkSigSP 1104 := writable (by decide) (by decide)
  have top : d.regs 2 = checkSigSP := built.2.2.2.1
  obtain ⟨z, first, pc, mem, regs⟩ :=
    moveVerifier false image ex safe read write (by decide) built.2.1 top
  obtain ⟨v, last, next, heap, rest⟩ :=
    moveVerifier true (first.mapped image ex.2) ex safe read write (by decide)
      pc (regs.1.trans top)
  have path : CheckedTrace routePolicy d v := first.trans last
  change v.pc = btcdRV64OpcodeCheckSigBase + 1964 at next
  have saved := regs.trans rest
  obtain ⟨out, test, branch, same, stack, thread, engine, len, err, data⟩ :=
    inspectInterface (path.mapped image ex.2) ex read (by decide) (saved.1.trans top)
  rw [← next] at test
  rw [mem] at heap
  change v.mem = verifierMoves d.mem at heap
  rw [heap, (verifierMoves_saved _).1, vm] at engine
  rw [heap, (verifierMoves_saved _).2, n] at len
  have even : out.pc.toNat % 2 = 0 := by rw [branch]; split <;> decide
  obtain ⟨checked, paired⟩ := routeStep code (path.trans test) even
  exact ⟨out, ⟨checked, by rw [err, branch], same.trans heap,
    ⟨stack, thread.trans (saved.2.1.trans g)⟩, ⟨engine, len⟩,
    err.trans saved.2.2.2.1, data.trans saved.2.2.2.2.1⟩, paired⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.copyRecord

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
