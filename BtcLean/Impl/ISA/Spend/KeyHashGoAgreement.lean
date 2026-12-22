import BtcLean.Impl.ISA.Spend.KeyHashAdmittedReturned
import BtcLean.Impl.ISA.Spend.KeyHashDerAgreement
import BtcLean.Impl.ISA.Spend.KeyHashMismatchAgreement

/-!
  # The two btcd executions for a selected key-hash input

  A constructor rejection takes precedence over either script. Otherwise
  the key digest selects EQUALVERIFY or CHECKSIG. The measured encoding
  decision determines whether the parser and signer run.

  Checked claims:
  * Both targets execute the branch selected by the actual spend.
  * Every applicable service continuation retains its scratch quantifiers.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- The selected input reaches the constructor error or the measured
Execute result on both targets, for every service scratch choice. -/
def GoKeyHash (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    UnexpectedWitness.Agreement flags coins i tx input coin
  else if Hash160.hash160 key.data = hash then
    if flags.derSig = true ∧ Der.isStrict signature.data.dropLast = false then
      ∃ fault, DerFailure.classify signature.data = some fault ∧
        ExecutedDer flags coins i tx input coin hash signature key fault
    else AdmittedExecuted flags coins i tx input coin hash signature key
  else MismatchAgreement flags coins i tx input coin hash signature key

/-- Both btcd executions cover the selected two-push key-hash spend
without any extra key, encoding, parser or method premise. -/
theorem go_keyHash_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    GoKeyHash flags coins i tx input coin hash signature key := by
  unfold GoKeyHash
  by_cases early : flags.witness = true ∧ tx.inputWitness i ≠ []
  · have run := classify_of_weight weight member ordered selected spent seq pk size combo
    rw [ite_eq_left early] at run ⊢
    exact run
  rw [ite_eq_right early]
  by_cases same : Hash160.hash160 key.data = hash
  · rw [ite_eq_left same]
    by_cases bad : flags.derSig = true ∧ Der.isStrict signature.data.dropLast = false
    · have run := (der_execute_of_weight weight member ordered selected spent seq pk size
        same combo bad.1 bad.2).2
      rw [GoDer, ite_eq_right early] at run
      rw [ite_eq_left bad]
      exact run
    have allowed : flags.derSig = true → Der.isStrict signature.data.dropLast = true := by
      intro on
      cases strict : Der.isStrict signature.data.dropLast
      · exact False.elim (bad ⟨on, strict⟩)
      rfl
    have run := admitted_execute_of_weight weight member ordered selected spent seq pk size
      same combo allowed
    rw [ite_eq_right early] at run
    rw [ite_eq_right bad]
    exact run
  have run := (reject_of_weight weight member ordered selected spent seq pk size same combo).2
  rw [ite_eq_right early] at run
  rw [ite_eq_right same]
  exact run

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
