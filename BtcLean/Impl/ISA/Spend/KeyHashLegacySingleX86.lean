import BtcLean.Impl.ISA.X86.EngineWitnessSingleReturn
import BtcLean.Impl.ISA.Spend.KeyHashLegacyBranchX86

/-!
  # A missing SIGHASH_SINGLE output on x86-64 btcd

  Checked claims:
  * The exceptional signing path returns the exact legacy digest.
  * Execution includes the actual MOVB, slice setup and RET after
    a scoped successful allocation with arbitrary private stack.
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

/-- The selected caller reaches the missing-output branch. Every
successful allocation response gives the actual digest slice at +101. -/
def XLegacySingle (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XHashThrough tx i input hash signature key verdict fun actual u =>
    actual = method ∧ ∃ v k, SigningCut u v 75 ∧ SingleRequest v k ∧
      ∀ scratch, ∃ g y, SingleGrant scratch k g ∧ SingleReturned g y ∧
        ShaReply.argument y.mem (y.regs 0) (y.regs 3) =
          (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes

variable {method : UInt8}

/-- The actual caller passes the final signature byte and selected
index to calcSignatureHash. For missing-output SINGLE the returned
slice contains the exact independent legacy signing digest. -/
theorem xLegacySingle (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    XLegacySingle tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply XHashThrough.advance (xLegacyBranch bounds ordered selected spent unlock locking
    size same passed)
  rintro _ _ actual u raw entry ⟨v, cut, code⟩
  have sameMethod := Option.some.inj (raw.symm.trans last)
  subst actual
  rw [ite_eq_left ⟨single, missing⟩] at cut
  obtain ⟨k, request⟩ := cut.request entry code
  refine ⟨rfl, v, k, cut, request, ?_⟩
  intro scratch
  obtain ⟨g, answer⟩ := request.grant cut entry scratch
  obtain ⟨y, ret⟩ := answer.returned request cut entry
  refine ⟨g, y, answer, ret, ?_⟩
  rw [Sighash.legacy_single_bug _ _ single missing]
  exact ret.bytes

/-- Block weight supplies the concrete layout bounds for the same
exceptional signing path and byte-for-byte digest readback. -/
theorem xLegacySingle_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    XLegacySingle tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacySingle (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last single missing

end BtcLean.Impl.ISA.Spend.KeyHashFixture
