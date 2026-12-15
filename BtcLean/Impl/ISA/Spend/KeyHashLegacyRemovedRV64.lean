import BtcLean.Impl.ISA.RV64.EngineWitnessRemovalResult
import BtcLean.Impl.ISA.Spend.KeyHashLegacyScanRV64

/-!
  # The RV64 legacy removal result for the selected key-hash spend

  Checked claims:
  * Each admitted pair of allocator scratch memories reaches the
    base verifier after the actual returns from both helpers.
  * The measured output equals independent deletion on the original
    inputs, with a precise flag and the original caller links.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine

/-- Each scanner reached from the original removal call returns
to the base verifier with the exact independent scriptCode. -/
def RVLegacyRemoved (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  RVLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ k l, PatternCall j k ∧ PatternRequest signature.data k l ∧
    ∀ scratch, ∃ u v w y z f g,
      PatternAllocation scratch signature.data l u ∧ PatternFilled j signature.data u v ∧
      PatternMove j signature.data v w ∧ PatternCopy signature.data w y ∧
      PatternOutput j signature.data y z ∧ PatternFind hash signature.data z f ∧
      findAndDelete (ShaReply.argument f.mem (f.regs 10) (f.regs 11))
        (ShaReply.argument f.mem (f.regs 13) (f.regs 14)) = keyHashCode hash signature.data ∧
      FindRequest f g ∧
      ∀ privateStack, ∃ b s, FindAllocation privateStack g b ∧
        RV64.CheckedTrace permissions b s ∧ s.mem = b.mem ∧
        FindAt hash signature.data 0 0 [] false s ∧
        ∃ t, RemovalResult hash signature.data j s t

/-- The two bounded allocations and measured moves produce the
independent script result on the same selected transaction. -/
theorem rvLegacyRemoved (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyRemoved tx i input hash signature key (scriptCheck .none coins i tx) := by
  apply RVLegacyThrough.loaded (rvLegacyScan bounds ordered selected spent unlock locking
    size same passed) bounds selected unlock size
  rintro _ _ _ _ call _ _ ⟨k, l, start, ask, go⟩
  refine ⟨k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, again⟩ :=
    go scratch
  refine ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, atStart, _⟩ := again privateStack
  exact ⟨b, s, answer, run, mem, atStart,
    atStart.finish call start ask grant fill move copy result find req answer mem⟩

/-- The same two concrete returns follow for a selected transaction
under the block weight bound and the explicit runtime services. -/
theorem rvLegacyRemoved_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyRemoved tx i input hash signature key (scriptCheck .none coins i tx) :=
  rvLegacyRemoved (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
