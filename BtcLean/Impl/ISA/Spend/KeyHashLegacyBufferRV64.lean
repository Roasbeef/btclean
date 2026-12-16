import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStored
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPreimageRV64

/-!
  # The regular RV64 signing buffer

  Checked claims:
  * The typed result allocation resumes the measured method at +472.
  * Every 32-byte result begins zero, and arbitrary private stack use
    preserves the independently read preimage.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer

variable {method : UInt8} {verdict : Bool}

/-- The measured caller keeps its transaction through an independent
stack choice at the actual allocation after input selection. -/
def RVBufferThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → Prop) : Prop :=
  RVInputSliceThrough tx i input hash signature key method verdict fun ptr _ _ w =>
    SigningPreimage tx i hash signature.data method w.mem ∧
    ∃ a, SigningRequest w a ∧ ∀ scratch, ∃ b, SigningGrant scratch a b ∧
      SigningHeld w.mem b.mem ∧ SigningPreimage tx i hash signature.data method b.mem ∧
      next ptr w b

/-- The returned pointer designates a zero array at the actual
ordinary signing continuation. -/
def RVLegacyBuffer (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVBufferThrough tx i input hash signature key method verdict fun _ _ b =>
    b.pc = btcdRV64CalcSignatureHashBase + 472 ∧
    ∀ n : Nat, n < 32 → b.mem (b.regs 10 + word n) = 0

/-- The checked allocation receives the actual array descriptor and
returns a fresh buffer with all signing inputs still available. -/
theorem rvLegacyBuffer (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyBuffer tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold RVLegacyBuffer RVBufferThrough
  apply RVInputSliceThrough.advance (rvLegacyPreimage bounds ordered selected spent unlock
    locking size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ site cut exit entry copied ready before
  obtain ⟨a, ask⟩ := ready.request site cut exit entry copied
  refine ⟨before, a, ask, ?_⟩
  intro scratch
  obtain ⟨b, grant⟩ := ask.grant scratch
  have held := grant.held ask
  refine ⟨b, grant, held, held.preimage site cut exit entry copied ready selected rfl unlock
    size regular, grant.caller.1.trans ask.call.2.1, ?_⟩
  rw [grant.ptr]
  exact grant.clear

/-- Block membership and the weight bound suffice for the same ordinary allocation. -/
theorem rvLegacyBuffer_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacyBuffer tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyBuffer (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
