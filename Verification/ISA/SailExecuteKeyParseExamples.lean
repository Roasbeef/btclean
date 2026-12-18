import SailExecuteKeyParseThrough
import SailExecuteKeyOperandExamples
import BtcLean.Impl.ISA.Spend.LegacyHashAllRejected

/-!
  # Four inputs at the same key parser entry

  A signature can consist of a method byte alone. The failed
  key fixture also changes the commitment to the supplied key,
  so the prior comparison still succeeds.

  Checked claims:
  * All four matched inputs reach the actual method-one request
    under every earlier scratch assignment.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend.LegacyHashExample (Fixture AllFields allCoins signedAll signedAll_fields invalidAll
  invalidAll_fields emptyAll emptyAll_fields failedKeyAll failedKeyAll_fields)

set_option maxRecDepth 65536

/-- Every scratch choice reaches the same selected input with a
full key and the signature prefix and method in distinct slots. -/
def ParseExample (f : Fixture) (coins : List Coin) : Prop :=
  ThroughParse f.tx coins 2 f.input f.coin f.hash f.signature f.key
      (fun _ out method => ParseView out f.tx.body 2 f.signature f.key method) ∧
    ∀ first second third left right, ∃ y result a s t u out,
      VerifyRun f.tx coins 2 f.input f.coin f.hash f.signature f.key
        first second third left right y result ∧
      CheckPath f.tx 2 f.input f.hash f.signature f.key result a ∧
      OperandPath f.tx 2 f.input f.hash f.signature f.key a s ∧
      ParsePath f.tx 2 f.input f.hash f.signature f.key a s t u out 1 ∧
      ParseView out f.tx.body 2 f.signature f.key 1

private theorem parseAt {f : Fixture} {coins : List Coin}
    (fits : ∃ b : BtcLean.Block, b.WeightWithinLimit ∧ f.tx ∈ b.txs.val)
    (spent : coins[2]? = some f.coin) (last : f.signature.data.getLast? = some 1) :
    ParseExample f coins := by
  obtain ⟨_, weight, member⟩ := fits
  have run := parse_of_weight weight member f.selected spent f.seq f.pk f.size f.same
  refine ⟨run, fun first second third left right => ?_⟩
  obtain ⟨y, result, a, s, t, u, out, method, history, call, ops, path, view⟩ :=
    run.witness first second third left right
  have eq := Option.some.inj (path.entry.encoding.last.symm.trans last)
  exact ⟨y, result, a, s, t, u, out, history, call, ops, eq ▸ path, eq ▸ view⟩

private theorem full {f : Fixture} (fields : AllFields f) : ParseExample f allCoins :=
  parseAt fields.1 fields.2.2.1 fields.2.2.2.2.2.2.1

/-- Both full signatures, the empty signature prefix and a failed
key example reach the actual key parser. No parser has replied yet. -/
theorem parseExamples :
    ParseExample signedAll allCoins ∧ ParseExample invalidAll allCoins ∧
    ParseExample emptyAll allCoins ∧
    ParseExample failedKeyAll (allCoins.set 2 failedKeyAll.coin) := by
  have empty := emptyAll_fields.2.2
  have failed := failedKeyAll_fields.2.2
  exact ⟨full signedAll_fields, full invalidAll_fields, parseAt empty.1 rfl empty.2.2.1,
    parseAt failed.1 rfl failed.2.2.1⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.parseExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
