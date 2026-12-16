import BtcLean.Impl.ISA.Spend.KeyHashLegacySecondX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireDriverReturn

/-!
  # The x86-64 double hash return to the signing routine

  Checked claims:
  * The two measured stack copies and RET preserve the complete signing result.
  * The caller reads the independent digest at +668 under all earlier choices.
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

/-- Continue from the precise response to the reached one-shot SHA call. -/
theorem XSecondThrough.advance {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XSecondThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z u v : X86.State} {scratch : Memory}
      {done : BodyReturned tx i hash signature.data method ptr q z},
      SecondGrant (hashAccess done.ctx.space.outputs.grant) scratch
        (Sighash.legacyPreimage (keyHashCode hash signature.data) tx.body i method.toUInt32) u v →
      PatternCode v.mem → P ptr w g x q z done v → Q ptr w g x q z done v) :
    XSecondThrough tx i input hash signature key method verdict Q := by
  unfold XSecondThrough at path ⊢
  apply XSumThrough.advance path
  intro ptr w g x q z u done _ _ answer access prior scratch
  obtain ⟨v, grant, held, code, rest⟩ := answer scratch
  exact ⟨v, grant, held, code, more grant code rest⟩

/-- The two stack copies and the driver's measured RET restore the
signing routine under the original transaction grants. -/
def XDriverThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XSecondThrough tx i input hash signature key method verdict fun ptr w g x q z done v =>
    let access := hashAccess done.ctx.space.outputs.grant
    ∃ y t, X86.CheckedTrace access v y ∧ X86.Returns access y (· = t) ∧
      DriverReturned v t ∧ PatternCode t.mem ∧ next ptr w g x q z done t

/-- Immediately after the driver's RET, RSP points to the independent
digest of the selected transaction, index, script and signing method. -/
def XLegacyDriver (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XDriverThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ _ t =>
    t.pc = btcdAMD64CalcSignatureHashBase + 668 ∧ t.regs 4 = signingSP + 8 ∧
    readLE t.mem (signingSP + 232) 8 = singlePtr ∧
    ShaReply.argument t.mem (t.regs 4) 32 =
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).val

/-- The checked driver copies and returns the exact independent legacy
digest under all choices on the reached ordinary path. -/
theorem xLegacyDriver (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyDriver tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacySecond bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacySecond at path
  unfold XLegacyDriver XDriverThrough
  apply XSecondThrough.advance path
  intro ptr w g x q z u v scratch done grant code _ access
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  obtain ⟨y, t, trace, ret, state⟩ := grant.restore (wirePrior done.ctx.space)
  refine ⟨y, t, trace, ret, state, ?_, state.pc, state.caller.1, state.result, ?_⟩
  · rw [state.mem]
    exact code.after (delivered_kept _)
  rw [state.digest, ← grant.caller.1]
  exact grant.digest valid regular

/-- This result also follows under block weight and membership. -/
theorem xLegacyDriver_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyDriver tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyDriver (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
