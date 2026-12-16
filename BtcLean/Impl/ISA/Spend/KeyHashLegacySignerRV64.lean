import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireSignerReturn
import BtcLean.Impl.ISA.Spend.KeyHashLegacyDriverRV64

/-!
  # The ordinary RV64 signing result reaches the base verifier

  Checked claims:
  * The preimage determines the allocated slice returned to the actual verifier continuation.
  * The caller retained its entry data throughout all private service choices.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer

variable {method : UInt8} {verdict : Bool}

open BtcLean.Serialize BtcLean.Impl.ISA.RV64

/-- Continue from the actual two copies and checked return, retaining
the same hash-driver entry under each permitted service response. -/
theorem RVDriverThrough.advance
    {P Q : Word → State → State → State → State → State → Prop}
    (path : RVDriverThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w b x d v z : State}, DriverReturned x.mem v z →
      P ptr w b x d z → Q ptr w b x d z) :
    RVDriverThrough tx i input hash signature key method verdict Q := by
  unfold RVDriverThrough at path ⊢
  apply RVSecondThrough.advance path
  intro ptr w b x d u v scratch _ result
  obtain ⟨z, done, rest⟩ := result
  exact ⟨z, done, more done rest⟩

/-- The verifier continuation follows the actual ordinary signer
return, including the copies and each preceding runtime choice. -/
def RVSignerThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → State → State → State → State → State → Prop) : Prop :=
  RVDriverThrough tx i input hash signature key method verdict fun ptr w b x d z =>
    ∃ c, SignerReturned x.mem z c ∧ next ptr w b x d c

/-- The returned digest slice is at the actual verifier PC, with
its original caller stack, complete 32-byte length and capacity. -/
def RVLegacySigner (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVSignerThrough tx i input hash signature key method verdict fun _ _ _ x _ c =>
    c.pc = btcdRV64BaseSigVerifierVerifyBase + 76 ∧
    c.regs 2 = removalSP ∧ c.regs 10 = singlePtr ∧ c.regs 11 = 32 ∧ c.regs 12 = 32 ∧
    SignerSaved x.mem c.mem ∧ ShaReply.argument c.mem (c.regs 10) (c.regs 11) =
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).val

/-- The serialized body and method determine the verifier's actual
returned slice for every regular signing mode and private stack choice. -/
theorem rvLegacySigner (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacySigner tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyDriver bounds ordered selected spent unlock locking size same
    passed last regular
  unfold RVLegacyDriver at path
  unfold RVLegacySigner RVSignerThrough
  apply RVDriverThrough.advance path
  intro ptr w b x d v z result previous
  obtain ⟨c, ret⟩ := result.signer
  exact ⟨c, ret, ret.pc, ret.caller.1, ret.slice.1, ret.slice.2.1, ret.slice.2.2, ret.outer,
    ret.data.trans previous.2.2.2⟩

/-- Block membership and weight imply the same returned digest slice. -/
theorem rvLegacySigner_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVLegacySigner tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacySigner (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
