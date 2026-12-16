import BtcLean.Impl.ISA.X86.EngineWitnessSigningStored
import BtcLean.Impl.ISA.Spend.KeyHashLegacyPreimageX86

/-!
  # The ordinary signing buffer

  Checked claims:
  * The checked ordinary allocator request uses the 32-byte
    array descriptor. Every private scratch choice leaves the
    measured transaction and independent preimage unchanged.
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

/-- The ordinary allocator follows the same reached caller. Its
private stack is independent of all previous allocation responses. -/
def XBufferThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : Word → X86.State → X86.State → Prop) : Prop :=
  XInputSliceThrough tx i input hash signature key method verdict fun ptr _ _ _ w =>
    SigningPreimage tx i hash signature.data method w.mem ∧
    ∃ k, SigningRequest w k ∧ ∀ scratch, ∃ g, SigningGrant scratch k g ∧
      SigningHeld w.mem g.mem ∧ SigningPreimage tx i hash signature.data method g.mem ∧
      next ptr w g

/-- At the ordinary continuation the caller has a zeroed 32-byte
buffer and the complete transaction and signing method. -/
def XLegacyBuffer (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XBufferThrough tx i input hash signature key method verdict fun _ _ g =>
    g.pc = btcdAMD64CalcSignatureHashBase + 605 ∧
    (∀ n : Nat, n < 32 → g.mem (g.regs 0 + word n) = 0)

/-- An explicit allocator response at the linked call site gives
the caller a new zeroed result buffer and leaves every input to
its signing digest available for the writer. -/
theorem xLegacyBuffer (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyBuffer tx i input hash signature key method (scriptCheck .none coins i tx) := by
  unfold XLegacyBuffer XBufferThrough
  apply XInputSliceThrough.advance (xLegacyPreimage bounds ordered selected spent unlock
    locking size same passed last regular)
  intro _ _ _ _ _ _ _ _ _ site cut exit entry start copy _ ready digest
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have base := (verifierInstalled entry.tx.valid fit unlock size input).1
  have image := signingCode base (signingInstalled entry.tx.valid fit unlock size input)
  have resources := image.after (site.kept.trans (entry.call.kept exit cut))
  obtain ⟨k, req⟩ := ready.request entry start copy resources
  refine ⟨digest, k, req, ?_⟩
  intro scratch
  obtain ⟨g, grant⟩ := req.grant scratch
  have held := grant.held req
  refine ⟨g, grant, held, held.preimage site cut exit entry start copy ready selected unlock
    size regular, grant.pc, ?_⟩
  rw [grant.result]
  exact grant.zero

/-- This result also follows under block weight and membership. -/
theorem xLegacyBuffer_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyBuffer tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyBuffer (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
