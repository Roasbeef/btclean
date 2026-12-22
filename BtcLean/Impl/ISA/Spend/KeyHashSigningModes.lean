import BtcLean.Impl.ISA.Spend.KeyHashSigningDecision
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSingle
import BtcLean.Impl.ISA.X86.EngineWitnessFlagSingle

/-!
  # The selected flagged spend through the signing mode branches

  After a successful parse, each machine reads the method byte.
  Only SINGLE reads the output count. SINGLE without a matching output
  returns the exceptional digest. All other cases reach the script filter.

  Checked claims:
  * Both targets return the independent digest on the exceptional path.
  * The original flags, transaction and input survive either path.
  * Every failed parse still supplies the public caller's false verdict.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- The selected spend either fails a parser or reaches the same
mode and output test on both targets. Missing-output SINGLE returns
the independent legacy digest after each allocation response. -/
def SigningModes (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  SigningThrough flags coins i tx input coin hash signature key
    (fun m => RV64.EngineWitness.WithWitness.SigningBranch m flags tx i hash signature)
    (fun m => X86.EngineWitness.WithWitness.SigningBranch m flags tx i hash signature)

/-- Both machines test the mode. Only SINGLE reads the output count.
A missing SINGLE output selects the exceptional return. All other
cases enter the script filter. -/
theorem SigningDecision.modes
    (path : SigningDecision flags coins i tx input coin hash signature key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash) :
    SigningModes flags coins i tx input coin hash signature key := by
  apply SigningThrough.advance path pk
  · exact fun caller _ entry view => RV64.EngineWitness.WithWitness.signingBranch caller entry view
  exact fun caller _ entry view => X86.EngineWitness.WithWitness.signingBranch caller entry view

/-- The weighted two-push spend follows its witness, key hash and
encoding branches. For matched lax parses the original method selects
the real exceptional digest return or the ordinary signing path. -/
theorem signing_modes_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else if Hash160.hash160 key.data = hash then
      if flags.derSig then EncodingDecision flags coins i tx input coin hash signature key
      else SigningModes flags coins i tx input coin hash signature key
    else MismatchAgreement flags coins i tx input coin hash signature key := by
  have branches := signing_of_weight weight member ordered selected spent seq pk size combo
  split_ifs at branches ⊢
  · exact branches
  · exact branches
  · exact branches.modes pk
  exact branches

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
