import BtcLean.Impl.ISA.X86.EngineWitnessPatternFind
import BtcLean.Impl.ISA.Spend.KeyHashLegacyHeaderX86

/-!
  # The x86-64 legacy deletion arguments

  Checked claims:
  * Every admitted allocator scratch leads to the linked copy call,
    a modeled byte transfer and the real encoder RET.
  * The two live slices at the next call are the selected 25-byte
    program and the complete signature push.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- The encoder appends the signature to the checked header, then the
removal helper passes both measured slices to the real deletion routine. -/
def XLegacyFind (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  XLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ l k, PatternEntry j l ∧ PatternAllocation signature l k ∧
      PatternSaved signature j k ∧ PatternCode k.mem ∧
      ∀ scratch, ∃ g o dest z1 z2 z3, BufferGrant patternAllocSP patternPtr
        (X86.Execute.patternLink signature.data.length) scratch k g ∧
        PatternHeader signature g o ∧ PatternMove signature j o dest ∧
        PatternCopy signature.data dest z1 ∧ PatternOutput j signature.data z1 z2 ∧
        PatternFind j hash signature.data z2 z3 ∧
        findAndDelete (ShaReply.argument z3.mem (z3.regs 0) (z3.regs 3))
          (ShaReply.argument z3.mem (z3.regs 7) (z3.regs 6)) = keyHashCode hash signature.data

/-- The checked path enters findAndDelete with exactly the source and
pattern used in the independent signing program. -/
theorem xLegacyFind (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyFind tx i input hash signature key (scriptCheck .none coins i tx) := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ :=
    xLegacyHeader bounds ordered selected spent unlock locking size same passed
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, verdict, l, k, start, request,
    saved, images, granted⟩
  have origin := reads.origin entry.encoding.parser unlock
  refine ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, invoke, reads, deletion, view, code, digest, verdict, l, k, start, request,
    saved, images, ?_⟩
  intro scratch
  obtain ⟨g, o, grant, header⟩ := granted scratch
  obtain ⟨dest, move⟩ := header.invoke request saved grant
  have source := move.source request saved grant header origin
  obtain ⟨z1, payload⟩ := move.copy source reads.full.2.2.2.2
  obtain ⟨z2, result⟩ := payload.finish start request saved grant header move
  obtain ⟨z3, find⟩ := result.find invoke reads payload size
  exact ⟨g, o, dest, z1, z2, z3, grant, header, move, payload, result, find,
    find.inputs size reads.full.2.2.2.2⟩

/-- The same call and readbacks hold in any transaction of a block
satisfying the weight limit. -/
theorem xLegacyFind_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyFind tx i input hash signature key (scriptCheck .none coins i tx) :=
  xLegacyFind (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
