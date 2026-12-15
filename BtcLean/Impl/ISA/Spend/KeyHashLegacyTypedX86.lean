import BtcLean.Impl.ISA.X86.EngineWitnessCloneTypes
import BtcLean.Impl.ISA.Spend.KeyHashLegacyCloneX86

/-!
  # The first typed x86-64 transaction copy response

  Checked claims:
  * The installed data supplies all four layouts in the caller.
    The first actual request gets a fresh input-pointer table.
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

/-- The original path carries the descriptor reads through to the
copy entry and permits independent private allocator stack data. -/
def XLegacyTyped (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XCloneThrough tx i input hash signature key method verdict fun _ a b =>
    CloneTypes a.mem ∧ ∃ space : TxCopy.Buffers permissions tx.body,
      ∀ scratch : Memory, ∃ c, CloneReply .inPtrs tx.body.inputs.val.length
        space.inputPointers scratch b c

/-- Both type pairs come from the mapped descriptors in the selected
transaction fixture. The first typed runtime response uses those reads. -/
theorem xLegacyTyped (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTyped tx i input hash signature key method (scriptCheck .none coins i tx) := by
  apply XHashThrough.advance (xLegacyClone bounds ordered selected spent unlock locking
    size same passed last regular)
  rintro _ _ _ _ _ original ⟨eq, v, k, s, y, t, cut, call, run, fs, mem, next, walk,
    exit, bp, link, read, a, b, entry, ask, _⟩
  have fit := entry.tx.limits.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have facts := CloneTypes.installed (signingInstalled entry.tx.valid fit unlock size input)
  have types := facts.after (original.kept.trans (entry.call.kept exit cut))
  exact ⟨eq, v, k, s, y, t, cut, call, run, fs, mem, next, walk, exit,
    bp, link, read, a, b, entry, ask, types, entry.space, ask.answer entry types⟩

/-- This result also follows under block weight and membership. -/
theorem xLegacyTyped_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    XLegacyTyped tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyTyped (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last regular

end BtcLean.Impl.ISA.Spend.KeyHashFixture
