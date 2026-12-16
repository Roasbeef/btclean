import BtcLean.Impl.ISA.Spend.KeyHashLegacySumX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSecondCode

/-!
  # The x86-64 stack result of double SHA-256

  Checked claims:
  * The actual first digest supplies the one-shot result under all lower scratch choices.
  * The 32 bytes at the reached stack pointer agree with the independent legacy digest.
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

/-- Keep both pushes and the original signing code when extending the
actual one-shot call under each allowed Sum reply. -/
theorem XSumThrough.advance {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XSumThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z u : X86.State}
      {done : BodyReturned tx i hash signature.data method ptr q z},
      SecondCall (hashAccess done.ctx.space.outputs.grant)
        (Sighash.legacyPreimage (keyHashCode hash signature.data) tx.body i method.toUInt32) u →
      PatternCode u.mem → P ptr w g x q z done u → Q ptr w g x q z done u) :
    XSumThrough tx i input hash signature key method verdict Q := by
  unfold XSumThrough at path ⊢
  apply XMessageThrough.advance path
  intro ptr w g x q z v done state tail
  obtain ⟨s, run, req, fs, push, answer⟩ := tail
  refine ⟨s, run, req, fs, push, fun scratch => ?_⟩
  obtain ⟨t, u, grant, call, arg, seg, link, rest⟩ := answer scratch
  exact ⟨t, u, grant, call, arg, seg, link, more arg (grant.retained state push link) rest⟩

/-- Each permitted private scratch choice resumes the driver with the
actual stack digest and the original caller resources. -/
def XSecondThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XSumThrough tx i input hash signature key method verdict fun ptr w g x q z done u =>
    let access := hashAccess done.ctx.space.outputs.grant
    let prior := Sighash.legacyPreimage (keyHashCode hash signature.data) tx.body i method.toUInt32
    ∀ scratch, ∃ v, SecondGrant access scratch prior u v ∧ DriverHeld v.mem ∧
      PatternCode v.mem ∧ next ptr w g x q z done v

/-- At the actual +187 continuation, the 32-byte stack result
is the independent legacy digest for this input and signing method. -/
def XLegacySecond (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XSecondThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ _ v =>
    v.pc = btcdAMD64DoubleHashRawBase + 187 ∧ v.regs 4 = driverSP + 8 ∧
    readLE v.mem signingSP 8 = btcdAMD64CalcSignatureHashBase + 668 ∧
    ShaReply.argument v.mem (v.regs 4) 32 =
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).val

/-- The scoped one-shot primitive computes the stack digest of the
original transaction's ordinary signing preimage for every admitted reply. -/
theorem xLegacySecond (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacySecond tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacySum bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacySum at path
  unfold XLegacySecond XSecondThrough
  apply XSumThrough.advance path
  intro ptr w g x q z u done call code _ access prior scratch
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨v, grant⟩ := call.grant scratch
  exact ⟨v, grant, grant.held, code.after grant.kept, grant.pc, grant.caller.1,
    grant.held.link, grant.digest valid regular⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacySecond_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacySecond tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacySecond (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
