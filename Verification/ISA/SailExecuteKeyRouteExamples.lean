import SailExecuteKeyRouteWitness
import SailExecuteKeyParseExamples

/-!
  # The original four inputs at the verifier branch

  The two full-width signature examples differ in ECDSA validity
  but reach the same successful parse. Empty DER and failed SEC1
  instead take the two distinct error arms.

  Checked claims:
  * All four selected inputs reach the corresponding return
    words under every scratch assignment.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend.LegacyHashExample (Fixture AllFields allCoins signedAll signedAll_fields invalidAll
  invalidAll_fields emptyAll emptyAll_fields failedKeyAll failedKeyAll_fields)
open Spend (keyParses signatureParses)

set_option maxRecDepth 65536

/-- The copied interface reaches the appropriate call on each
scratch assignment, with this key result and signature predicate.
The latter predicate only causes a call if the key parses. -/
def RouteExample (f : Fixture) (coins : List Coin) (keyOK sigOK : Bool) : Prop :=
  keyParses f.key.data = keyOK ∧ signatureParses f.signature.data.dropLast = sigOK ∧
  ThroughRoute f.tx coins 2 f.input f.coin f.hash f.signature f.key
      (fun z r method => RouteView z r f.tx.body 2 f.hash f.signature f.key method) ∧
  ∀ first second third left right keyScratch sigScratch, ∃ z r,
    RouteRun f.tx coins 2 f.input f.coin f.hash f.signature f.key
      first second third left right keyScratch sigScratch z r 1 ∧
    RouteView z r f.tx.body 2 f.hash f.signature f.key 1 ∧
    RouteWords r (keyOK && sigOK)

private theorem routeAt {f : Fixture} {coins : List Coin} {keyOK sigOK : Bool}
    (fits : ∃ b : BtcLean.Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val)
    (spent : coins[2]? = some f.coin) (last : f.signature.data.getLast? = some 1)
    (key : keyParses f.key.data = keyOK)
    (body : signatureParses f.signature.data.dropLast = sigOK) :
    RouteExample f coins keyOK sigOK := by
  obtain ⟨_, weight, member⟩ := fits
  have run := route_of_weight weight member f.selected spent f.seq f.pk f.size f.same
  refine ⟨key, body, run, fun first second third left right keyScratch sigScratch => ?_⟩
  obtain ⟨z, r, method, history, view⟩ :=
    run.witness first second third left right keyScratch sigScratch
  have words := view.words
  have eq := Option.some.inj (view.last.symm.trans last)
  rw [key, body] at words
  exact ⟨z, r, eq ▸ history, eq ▸ view, words⟩

private theorem completePair {f : Fixture} (fields : AllFields f) :
    RouteExample f allCoins true true :=
  routeAt fields.1 fields.2.2.1 fields.2.2.2.2.2.2.1 fields.2.2.2.1 fields.2.2.2.2.1

/-- The two full signatures both parse. The method-only signature
and the failed-key case both reach the typed error request.
No ECDSA result is assumed on the successful parsing arm. -/
theorem routeExamples :
    RouteExample signedAll allCoins true true ∧ RouteExample invalidAll allCoins true true ∧
    RouteExample emptyAll allCoins true false ∧
    RouteExample failedKeyAll (allCoins.set 2 failedKeyAll.coin) false true := by
  obtain ⟨key, empty, fields⟩ := emptyAll_fields
  obtain ⟨bad, pair, failed⟩ := failedKeyAll_fields
  exact ⟨completePair signedAll_fields, completePair invalidAll_fields,
    routeAt fields.1 rfl fields.2.2.1 key (by rw [empty]; rfl),
    routeAt failed.1 rfl failed.2.2.1 bad pair⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.routeExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
