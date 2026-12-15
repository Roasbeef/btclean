import BtcLean.Impl.ISA.X86.EngineWitnessCloneRequest
import BtcLean.Impl.ISA.Spend.KeyHashLegacyStrippedX86

/-!
  # The first allocation in the x86-64 legacy transaction copy

  Checked claims:
  * The selected transaction reaches shallowCopyTx with its entire
    original body. The first makeslice uses the measured input count.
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

/-- The checked execution reaches the copier's first request with the
same earlier steps, service choices and script as the separator scan. -/
def XCloneThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (more : Word → X86.State → X86.State → Prop) : Prop :=
  XHashThrough tx i input hash signature key verdict fun actual u =>
    let code := keyHashCode hash signature.data
    actual = method ∧ ∃ v k s y t, SigningCut u v 107 ∧ StripCall u v k ∧
      X86.CheckedTrace permissions k s ∧ s.fsBase = k.fsBase ∧ s.mem = stripMemory k ∧
      StripNext s y ∧ StripWalk (u.regs 0) code 0 y t ∧ StripReturned (u.regs 0) code v t ∧
      readLE t.mem (signingSP + 240) 8 = removalSP + 160 ∧
      readLE t.mem (signingSP + 248) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101 ∧
      ShaReply.argument t.mem (t.regs 0) (t.regs 3) = Sighash.removeCodeSeparators code ∧
      ∃ a b, CloneAt tx.body i method (u.regs 0) code t a ∧ CloneRequest tx.body a b ∧
        more (u.regs 0) a b

variable {method : UInt8}

/-- Subsequent proofs keep the same earlier steps and reached allocation. -/
theorem XCloneThrough.advance {verdict : Bool} {P Q : Word → X86.State → X86.State → Prop}
    (path : XCloneThrough tx i input hash signature key method verdict P)
    (more : ∀ {ptr t a b}, CloneAt tx.body i method ptr (keyHashCode hash signature.data) t a →
      CloneRequest tx.body a b → P ptr a b → Q ptr a b) :
    XCloneThrough tx i input hash signature key method verdict Q := by
  apply XHashThrough.advance path
  rintro _ _ _ _ _ _ ⟨eq, v, k, s, y, t, cut, call, run, fs, mem, next, walk, exit,
    bp, link, read, a, b, entry, ask, old⟩
  exact ⟨eq, v, k, s, y, t, cut, call, run, fs, mem, next, walk, exit,
    bp, link, read, a, b, entry, ask, more entry ask old⟩

/-- The pointer table request is reached before any allocator reply. -/
def XLegacyClone (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XCloneThrough tx i input hash signature key method verdict fun _ _ _ => True

/-- For every ordinary mode, the same signing trace requests the
first pointer table with this transaction's input count. -/
theorem xLegacyClone (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyClone tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply XHashThrough.advance (xLegacyStripped bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro _ _ actual u _ original ⟨eq, v, k, s, y, t, cut, call, run, fs, mem, next, walk,
    exit, bp, link, read⟩
  subst actual
  obtain ⟨a, entry⟩ := exit.enterClone cut original selected rfl unlock size
  obtain ⟨b, ask⟩ := entry.request
  exact ⟨rfl, v, k, s, y, t, cut, call, run, fs, mem, next, walk, exit,
    bp, link, read, a, b, entry, ask, trivial⟩

/-- The same allocation request follows under block weight and membership. -/
theorem xLegacyClone_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyClone tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyClone (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
