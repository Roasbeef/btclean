import BtcLean.Impl.ISA.Spend.KeyHashMismatchAgreement
import BtcLean.Impl.ISA.RV64.VerifyBackupRejectWitness
import BtcLean.Impl.ISA.X86.VerifySavedPairWeight

/-!
  # Four linked rejections of a P2PKH commitment mismatch

  A nonempty unexpected witness can make btcd reject in NewEngine.
  Core reaches EQUALVERIFY with either witness. Compare public
  verdicts on the same selected input while keeping both error
  conventions and the allowed service responses explicit.

  Checked claims:
  * With WITNESS implying P2SH, all four binaries agree on rejection.
  * Both Go constructors or both Execute calls report the false verdict.
  * Both Core invocations release their live stacks and return error 11.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- The two Go interfaces and two C++ returns agree with Script on
one selected input. The witness and flags choose the Go return site.
Each execution retains its own service quantifiers. -/
def FourMismatch (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  let ok := scriptCheck flags coins i tx
  ok = false ∧
  (if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    UnexpectedWitness.Agreement flags coins i tx input coin
  else MismatchAgreement flags coins i tx input coin hash signature key) ∧
  RV64.VerifySplitFixture.Flagged.RejectsCommitment flags tx i input coin hash signature key ok ∧
  X86.Verify.SequencePool.KeyHash.Backup.LoadedPair flags tx i input coin ∧
  X86.Verify.SequencePool.KeyHash.Backup.RejectsCommitment
    (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty flags
    input.scriptSig.code.val coin.output.scriptPubKey.code.val hash signature.data key.data ok

/-- If the second push hashes to a different commitment, all four
linked callers reject the selected input under every flag record
with WITNESS implying P2SH, including a nonempty unexpected witness. -/
theorem reject_four_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash)
    (combo : flags.witness = true → flags.p2sh = true) :
    FourMismatch flags coins i tx input coin hash signature key := by
  obtain ⟨reject, engines⟩ := reject_of_weight weight member ordered selected spent seq pk size
    different combo
  obtain ⟨_, rv⟩ := RV64.VerifySplitFixture.Flagged.rejectCommitment_of_weight flags
    weight member ordered selected spent seq pk size different
  obtain ⟨loader, _, x⟩ :=
    X86.Verify.SequencePool.KeyHash.Backup.rejectCommitment_of_weight flags
      weight member ordered selected spent seq pk size different
  exact ⟨reject, engines, rv, loader, x⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
