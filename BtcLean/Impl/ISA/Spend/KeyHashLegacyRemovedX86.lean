import BtcLean.Impl.ISA.X86.EngineWitnessRemovalResult
import BtcLean.Impl.ISA.Spend.KeyHashLegacyScanX86

/-!
  # The x86-64 legacy script code after signature removal

  Checked claims:
  * A selected legacy input with a matching key hash and successful
    parse replies reaches the actual base verifier after both returns.
  * The returned slice and flag describe deletion of the canonical
    push of the full signature. Both allocator choices stay explicit.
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

/-- Each choice of earlier replies and the two allocation scratch
regions leads from this removal entry to the measured result. -/
def XLegacyRemoved (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  XLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ l k, PatternEntry j l ∧ PatternAllocation signature l k ∧
      PatternSaved signature j k ∧ PatternCode k.mem ∧
      ∀ scratch, ∃ g o dest z1 z2 z3 a, BufferGrant patternAllocSP patternPtr
        (X86.Execute.patternLink signature.data.length) scratch k g ∧
        PatternHeader signature g o ∧ PatternMove signature j o dest ∧
        PatternCopy signature.data dest z1 ∧ PatternOutput j signature.data z1 z2 ∧
        PatternFind j hash signature.data z2 z3 ∧
        findAndDelete (ShaReply.argument z3.mem (z3.regs 0) (z3.regs 3))
          (ShaReply.argument z3.mem (z3.regs 7) (z3.regs 6)) = keyHashCode hash signature.data ∧
        FindRequest z3 a ∧ ∀ privateStack, ∃ b s,
          BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) privateStack a b ∧
          X86.CheckedTrace permissions b s ∧ s.mem = b.mem ∧
          FindAt hash signature.data 0 0 [] false s ∧ ∃ t, RemovalResult hash signature.data j s t

/-- Both returns deliver the exact independent deletion result to
the legacy base verifier for the same selected input. -/
theorem xLegacyRemoved (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyRemoved tx i input hash signature key (scriptCheck .none coins i tx) := by
  apply XLegacyThrough.advance (xLegacyScan bounds ordered selected spent unlock locking
    size same passed)
  rintro _ _ _ _ entry data ⟨l, k, start, request, saved, code, earlier⟩
  refine ⟨l, k, start, request, saved, code, ?_⟩
  intro scratch
  obtain ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, later⟩ := earlier scratch
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, view, _⟩ := later privateStack
  exact ⟨b, s, answer, run, mem, view, view.finish entry data start request grant header
    move payload result find ask answer mem⟩

/-- The selected transaction's weight bound supplies the layout limits
for this same checked return and script readback. -/
theorem xLegacyRemoved_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyRemoved tx i input hash signature key (scriptCheck .none coins i tx) :=
  xLegacyRemoved (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
