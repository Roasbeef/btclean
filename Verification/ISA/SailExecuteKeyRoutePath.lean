import SailExecuteKeyRouteSend

/-!
  # From the paired constructor to the two actual calls

  The original loader supplies the whole route table. Earlier
  writes preserve it through parsing, construction and both
  handler copies.

  Checked claims:
  * Either the verifier or the allocator is reached from the
      selected transaction by a single paired client path.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierInstalled verifierDataInstalled Routed routeCode
  verifierExtrasInstalled)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t u out v w y z b d r : State} {method : UInt8}

/-- The interface check sees the actual copied record. Both paired
segments have exactly the same endpoints as the checked client. -/
structure RoutePath (signature : Script.Token) (d z r : State) : Prop where
  /-- The handler tests the interface returned by its own constructor. -/
  copy : EngineWitness.KeyHash.Copied signature d z
  /-- The two measured copy loops and test run in the paired semantics. -/
  moves : Relation.ReflTransGen (PairedIn ram RouteImages) d z
  /-- The test selects the actual receiver or error allocation. -/
  call : Routed z r
  /-- The paired branch reaches that same invocation. -/
  steps : Relation.ReflTransGen (PairedIn ram RouteImages) z r

/-- All instructions from the constructor link to the selected call
agree with Sail on the actual image and the measured return. -/
theorem BuildPath.route (built : BuildPath t w y b d)
    (ret : ParserReturn t v w method signature key)
    (path : ParsePath tx i input h signature key a s t u out method)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    ∃ z r, RoutePath signature d z r := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨ok, images⟩ := verifierInstalled valid fit unlock size input
  have initial := routeCode ok images (verifierDataInstalled valid fit unlock size input)
    (verifierExtrasInstalled valid fit unlock size input)
  have entry := path.entry.encoding.parser
  obtain ⟨choice, _, back, _, output, _⟩ := built
  have code := initial.after (entry.kept.trans (output.kept back choice ret.1))
  obtain ⟨z, copy, moves⟩ := copyRecord output back choice ret.1 entry code
  obtain ⟨r, call, steps⟩ := sendRecord copy (code.after copy.kept)
  exact ⟨z, r, copy, moves, call, steps⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.BuildPath.route

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
