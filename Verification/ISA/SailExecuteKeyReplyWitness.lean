import SailExecuteKeyReplyThrough

/-!
  # An explicit parser run for every scratch choice

  Keep the actual key request and reached parser service state
  beside both the measured branch and the return. A separate
  projection accepts arbitrary admitted response states.

  Checked claims:
  * A witness reaches the same caller under every scratch choice.
  * Every admitted response leads to the same paired continuation.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (prior)
open EngineWitness.KeyHash (ParseExit parseReply)
open Spend (keyParses)

set_option maxRecDepth 65536

variable {tx : Tx} {coins : List Coin} {input : TxIn} {coin : Coin} {i : Nat} {h : List UInt8}
  {signature key : Script.Token} {P : State → State → State → UInt8 → Prop}

/-- The caller at +134 is the one reached by these seven scratch
choices from the selected input. The key failure arm never reads
the last choice. -/
def ReplyRun (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token)
    (first second third left right keyScratch sigScratch : Memory)
    (t y z : State) (method : UInt8) : Prop :=
  ∃ dispatch result a s u out v w,
    VerifyRun tx coins i input coin h signature key
      first second third left right dispatch result ∧
    CheckPath tx i input h signature key result a ∧
    OperandPath tx i input h signature key a s ∧
    ParsePath tx i input h signature key a s t u out method ∧
    ParseView out tx.body i signature key method ∧
    KeyBranch t out method signature key keyScratch v w ∧
    SignatureReply t v w method signature key sigScratch y ∧
    ParserReturn t y z method signature key

/-- The measured return, including the branch and its caller, is
inhabited for every selected assignment of all scratch memories. -/
theorem ThroughReply.witness
    (run : ThroughReply tx coins i input coin h signature key P)
    (first second third left right keyScratch sigScratch : Memory) :
    ∃ t y z method, ReplyRun tx coins i input coin h signature key
        first second third left right keyScratch sigScratch t y z method ∧
      P t y z method := by
  obtain ⟨dispatch, result, a, s, t, u, out, method, prior, caller, ops, path, replies⟩ :=
    ThroughParse.witness run first second third left right
  obtain ⟨v, w, y, branch, answer, z, ret, next⟩ := replies.witness keyScratch sigScratch
  exact ⟨t, y, z, method, ⟨dispatch, result, a, s, u, out, v, w, prior, caller, ops,
    path, path.reads, branch, answer, ret⟩, next⟩

/-- Every admitted key response reaches the checked branch on
that actual return, and every admitted signature reply on the
success arm feeds the paired RET and its continuation. -/
theorem ThroughReply.responses
    (run : ThroughReply tx coins i input coin h signature key P) :
    ThroughParse tx coins i input coin h signature key fun t out method =>
      ∀ keyScratch v, parseReply keyScratch out = some v →
        ∃ w, KeyBranch t out method signature key keyScratch v w ∧
          if keyParses key.data then
            ∀ sigScratch, (∃ y, parseReply sigScratch w = some y) ∧
              ∀ y, parseReply sigScratch w = some y →
                SignatureReply t v w method signature key sigScratch y ∧
                ∃ z, ParserReturn t y z method signature key ∧ P t y z method
          else ParseExit t method signature key w ∧
            ∃ z, ParserReturn t w z method signature key ∧ P t w z method := by
  apply ThroughParse.extend run
  intro _ _ _ _ _ _ _ _ _ _ replies _ _ actual
  exact replies.resume actual

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughReply.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughReply.responses

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
