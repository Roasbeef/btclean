import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginDriverX86

/-!
  # The x86-64 ordinary signing return

  Checked claims:
  * The selected verifier receives the exact independent legacy digest in the allocated slice.
  * The checked return retains the same CHECKSIG invocation and script operands.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

variable {method : UInt8}

open BtcLean.Serialize

/-- Each driver response leads through the 32-byte copy and checked
return to the actual base verifier, with its original caller. -/
def XSignerThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : X86.State → X86.State → Prop) : Prop :=
  XDriverThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ done t =>
    let access := hashAccess done.ctx.space.outputs.grant
    ∃ j s u v a y, SignerOrigin tx i input hash signature key method j u ∧
      LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
        tx.body i hash signature.data method j s u ∧ DriverReturned v t ∧
      X86.CheckedTrace access t a ∧ X86.Returns access a (· = y) ∧
      SignerReturned u t y ∧ next j y

/-- The verifier sees the independent digest in a 32-byte
slice at the original allocation under every earlier choice. -/
def XLegacySigner (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XSignerThrough tx i input hash signature key method verdict fun _ y =>
    y.pc = btcdAMD64BaseSigVerifierVerifyBase + 101 ∧ y.regs 0 = singlePtr ∧
    y.regs 3 = 32 ∧ y.regs 1 = 32 ∧
    ShaReply.argument y.mem (y.regs 0) (y.regs 3) =
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).val

/-- The real signer returns the legacy digest to this verifier for
every regular signing mode and every prior service choice. -/
theorem xLegacySigner (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacySigner tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyDriver bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyDriver at path
  unfold XLegacySigner XSignerThrough
  apply XDriverThrough.linked path
  rintro j s u _ _ _ _ _ _ t v _ done origin site alloc state frame ⟨_, _, _, digest⟩
  obtain ⟨a, y, run, ret, returned⟩ :=
    state.finish site frame alloc (wirePrior done.ctx.space)
  exact ⟨j, s, u, v, a, y, origin, site, state, run, ret, returned,
    returned.pc, returned.slice.1, returned.slice.2.1, returned.slice.2.2,
    returned.bytes.trans digest⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacySigner_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacySigner tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacySigner (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
