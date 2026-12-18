import SailExecuteKeyReplyWords
import SailExecuteKeyParseExamples

/-!
  # Two parsed pairs and the two early parser exits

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

/-- The selected parser execution reaches +134 on every allowed
scratch assignment, with this key result and signature predicate.
The latter predicate only causes a call if the key parses. -/
def ReplyExample (f : Fixture) (coins : List Coin) (keyOK sigOK : Bool) : Prop :=
  keyParses f.key.data = keyOK ∧ signatureParses f.signature.data.dropLast = sigOK ∧
  ThroughReply f.tx coins 2 f.input f.coin f.hash f.signature f.key
      (fun _ _ z method => ReplyView z f.tx.body 2 f.signature f.key method) ∧
  ∀ first second third left right keyScratch sigScratch, ∃ t y z,
    ReplyRun f.tx coins 2 f.input f.coin f.hash f.signature f.key
      first second third left right keyScratch sigScratch t y z 1 ∧
    ReplyWords z (keyOK && sigOK) 1 ∧
    (z.regs 11 ≠ 0 → ∀ digest, BtcLean.Secp256k1.Ecdsa.verifyEncoded false
      f.key.data f.signature.data.dropLast digest = false)

private theorem replyAt {f : Fixture} {coins : List Coin} {keyOK sigOK : Bool}
    (fits : ∃ b : BtcLean.Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val)
    (spent : coins[2]? = some f.coin) (last : f.signature.data.getLast? = some 1)
    (key : keyParses f.key.data = keyOK)
    (body : signatureParses f.signature.data.dropLast = sigOK) :
    ReplyExample f coins keyOK sigOK := by
  obtain ⟨_, weight, member⟩ := fits
  have run := reply_of_weight weight member f.selected spent f.seq f.pk f.size f.same
  refine ⟨key, body, run, fun first second third left right keyScratch sigScratch => ?_⟩
  obtain ⟨t, y, z, method, history, view⟩ :=
    run.witness first second third left right keyScratch sigScratch
  have words := view.words
  obtain ⟨_, _, _, _, _, _, read, _⟩ := view
  have eq := Option.some.inj (read.symm.trans last)
  rw [key, body, eq] at words
  exact ⟨t, y, z, eq ▸ history, words, history.rejected⟩

private theorem completePair {f : Fixture} (fields : AllFields f) :
    ReplyExample f allCoins true true :=
  replyAt fields.1 fields.2.2.1 fields.2.2.2.2.2.2.1 fields.2.2.2.1 fields.2.2.2.2.1

/-- The two full signatures both parse. The method-only signature
and the failed-key case use distinct paths to the same error words.
No ECDSA result is assumed on the successful parsing arm. -/
theorem replyExamples :
    ReplyExample signedAll allCoins true true ∧ ReplyExample invalidAll allCoins true true ∧
    ReplyExample emptyAll allCoins true false ∧
    ReplyExample failedKeyAll (allCoins.set 2 failedKeyAll.coin) false true := by
  obtain ⟨key, empty, fields⟩ := emptyAll_fields
  obtain ⟨bad, pair, failed⟩ := failedKeyAll_fields
  exact ⟨completePair signedAll_fields, completePair invalidAll_fields,
    replyAt fields.1 rfl fields.2.2.1 key (by rw [empty]; rfl),
    replyAt failed.1 rfl failed.2.2.1 bad pair⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.replyExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
