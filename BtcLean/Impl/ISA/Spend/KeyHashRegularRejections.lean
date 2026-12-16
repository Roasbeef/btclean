import BtcLean.Impl.ISA.Spend.KeyHashFourObserved
import BtcLean.Impl.ISA.Spend.KeyHashParseExitRV64
import BtcLean.Impl.ISA.Spend.KeyHashParseExitX86
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterModeRejection
import BtcLean.Impl.ISA.X86.VerifyUnlockRegularRejection

/-!
  # Parser failures after regular legacy signing

  A failed key parse or an empty signature body stops btcd
  before hashing. Core computes a regular digest on the same
  transaction before returning the rejection.

  Checked claims:
  * The selected Script input and all four public calls reject.
  * All four paths have joint witnesses for each x86-64 scratch choice.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- Both btcd executions and both Core verifiers reach their public
return paths for the same parser failure and indicated verdict. -/
def RegularRejections (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (method : UInt8) (verdict : Bool) : Prop :=
  RVParseRejects tx i input hash signature key verdict ∧
    XParseRejects tx i input hash signature key verdict ∧
    RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes.Rejects encode tx i input coin hash
      signature key method verdict ∧
    X86.Verify.SequencePool.KeyHash.RejectsRegular encode tx i input coin hash
      signature key method verdict

/-- For a matching recognized key and a regular signing method,
a failed key parse or empty DER body forces all four linked public
calls to reject, in agreement with Script on the selected input. -/
theorem reject_regular_four_of_weight (encode : Point → Vector UInt8 64)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (bad : keyParses key.data = false ∨ signature.data.dropLast = []) :
    scriptCheck .none coins i tx = false ∧
      RegularRejections encode tx i input coin hash signature key method
        (scriptCheck .none coins i tx) := by
  have failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false :=
    bad.imp_right fun empty => by rw [empty]; rfl
  obtain ⟨check, rv⟩ := rvParseReject_of_weight weight member ordered selected spent seq pk size
    same failed
  exact ⟨check, rv, (xParseReject_of_weight weight member ordered selected spent seq pk size
      same failed).2,
    (RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes.reject_of_weight encode weight
      member ordered selected spent seq pk size same shape last regular bad).2,
    (X86.Verify.SequencePool.KeyHash.rejectRegular_of_weight encode weight member ordered selected
      spent seq pk size same shape last regular bad).2⟩

/-- The two Go parser errors and the two measured Core parser
returns refer to the same selected public calls. -/
def RegularFailedPaths (encode : Point → Vector UInt8 64) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) (method : UInt8)
    (choices : LegacyScratch) (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State)
    (xc : X86.State) : Prop :=
  RegularRejections encode tx i input coin hash signature key method false ∧
    RVParseExit tx i input hash false rv ∧ XParseExit tx i input hash false x ∧
    RV64.VerifySplitFixture.KeyHash.LegacyWriter.Modes.Rejection encode tx i coin hash
      signature.data key.data method rc ∧
    X86.Verify.SequencePool.KeyHash.RegularRejection encode tx i input coin hash
      signature.data key.data method choices xc

/-- Every choice of writer scratch admits a joint rejection
at all four public callers, with both Core frames restored. -/
theorem RegularRejections.returned
    (runs : RegularRejections encode tx i input coin hash signature key method false)
    (shape : HasKeyShape key.data) (choices : LegacyScratch) :
    ∃ rv x rc xc, RegularFailedPaths encode tx i input coin hash signature key method
        choices rv x rc xc ∧ PublicVerdicts tx i input hash false rv x rc xc := by
  obtain ⟨rv, r, _⟩ := runs.1.witness
  obtain ⟨x, t, _⟩ := runs.2.1.witness
  obtain ⟨rc, path⟩ := runs.2.2.1.witness shape
  obtain ⟨xc, endAt⟩ := runs.2.2.2.witness choices
  exact ⟨rv, x, rc, xc, ⟨runs, r, t, path, endAt⟩,
    .ofParse r t ⟨path.result.1, path.restored, path.result.2⟩
      ⟨endAt.result.1, endAt.restored.1, endAt.restored.2, endAt.result.2⟩⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
