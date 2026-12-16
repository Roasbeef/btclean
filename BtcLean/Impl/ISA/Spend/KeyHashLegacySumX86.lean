import BtcLean.Impl.ISA.Spend.KeyHashLegacyMessageX86
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSecondCall

/-!
  # The x86-64 double-hash driver passes the first digest

  Checked claims:
  * Each Sum reply reaches the second SHA call with the actual 32-byte digest.
  * Hashing the reached bytes gives the independent signing digest.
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

/-- Retain the complete preimage, the same writer response and both returns. -/
theorem XMessageThrough.advance {verdict : Bool}
    {P Q : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop}
    (path : XMessageThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr : Word} {w g x q z v : X86.State}
      {done : BodyReturned tx i hash signature.data method ptr q z},
      MessageReady q.mem (Sighash.legacyPreimage (keyHashCode hash signature.data)
        tx.body i method.toUInt32) v →
      P ptr w g x q z done v → Q ptr w g x q z done v) :
    XMessageThrough tx i input hash signature key method verdict Q := by
  unfold XMessageThrough at path ⊢
  apply XTagWriterThrough.advance path
  intro ptr w g x q z t done _ tail
  obtain ⟨req, answer⟩ := tail
  refine ⟨req, fun scratch => ?_⟩
  obtain ⟨u, s, v, reply, back, ret, state, fs, rest⟩ := answer scratch
  exact ⟨u, s, v, reply, back, ret, state, fs, more state rest⟩

/-- Sum receives the actual receiver and a nil prefix. Each admitted
reply forwards its returned slice through the second linked call. -/
def XSumThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : ∀ (ptr : Word) (_w _g _x q z : X86.State),
      BodyReturned tx i hash signature.data method ptr q z → X86.State → Prop) : Prop :=
  XMessageThrough tx i input hash signature key method verdict fun ptr w g x q z done v =>
    let access := hashAccess done.ctx.space.outputs.grant
    let prior := Sighash.legacyPreimage (keyHashCode hash signature.data) tx.body i method.toUInt32
    ∃ s, X86.CheckedTrace access v s ∧ WireSumRequest access prior s ∧
      s.fsBase = v.fsBase ∧ Scan.Framed v.mem s.mem driverSP 8 ∧
      ∀ scratch, ∃ t u, WireSumGrant access scratch prior s t ∧
        X86.CheckedTrace access t u ∧ SecondCall access prior u ∧
        u.fsBase = t.fsBase ∧ Scan.Framed t.mem u.mem driverSP 8 ∧ next ptr w g x q z done u

/-- The driver reaches its second SHA call with the first digest.
The signature digest here is the mathematical hash on those actual bytes. -/
def XLegacySum (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XSumThrough tx i input hash signature key method verdict fun _ _ _ _ _ _ _ u =>
    u.pc = btcdAMD64Sha256Base ∧ readLE u.mem (u.regs 4) 8 = btcdAMD64DoubleHashRawBase + 187 ∧
    u.regs 0 = sumPtr ∧ u.regs 3 = 32 ∧ u.regs 1 = 32 ∧
    let code := keyHashCode hash signature.data
    let bytes := ShaReply.argument u.mem (u.regs 0) (u.regs 3)
    bytes = Sha256.sha256 (Sighash.legacyPreimage code tx.body i method.toUInt32) ∧
      Sha256.sha256 bytes = (Sighash.legacy code tx i method.toUInt32).val

/-- The measured first hash response supplies the 32-byte slice at
the original second call under the same preceding transaction edits. -/
theorem xLegacySum (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacySum tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacyMessage bounds ordered selected spent unlock locking size same passed
    last regular
  unfold XLegacyMessage at path
  unfold XLegacySum XSumThrough
  apply XMessageThrough.advance path
  intro ptr w g x q z v done state _
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have prev := wirePrior done.ctx.space
  obtain ⟨s, path, req, fs, push⟩ := state.sum done.ctx.space
  refine ⟨s, path, req, fs, push, fun scratch => ?_⟩
  obtain ⟨t, reply⟩ := req.grant prev scratch
  obtain ⟨u, call, arg, segment, link⟩ := reply.submit prev
  exact ⟨t, u, reply, call, arg, segment, link, arg.pc, arg.link,
    arg.slice.1, arg.slice.2.1, arg.slice.2.2, arg.argument, arg.digest valid regular⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacySum_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacySum tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacySum (TxLimits.of_weight weight member) ordered selected spent unlock locking
    size same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
