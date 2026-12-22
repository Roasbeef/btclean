import BtcLean.Impl.ISA.X86.VerifySavedPairMethodCountSource
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodOneWeight

/-!
  # The selected signing prefix for every flagged regular input

  Follow the matching P2PKH caller through the constructor, first
  service reply and CompactSize helper. The expected test is still a
  readback at hash entry. The writer has buffered the actual version
  and input count at the later return.

  Checked claims:
  * Every admitted response sequence reaches the selected input loop.
  * The exact preimage prefix, caller and original flags survive together.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {hash : List UInt8}

open BtcLean.Secp256k1
open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

variable {method : UInt8}

/-- Every admitted comparison on a regular method enters the
version writer. For any first reply and any count scratch bytes the
same invocation reaches the input loop with its caller intact. -/
theorem reachMethodCount_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (last : left.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ThroughCompare flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
          ∃ t d ctor back call,
            MethodDecision flags tx i coin hash left.data right.data ptr address method
              s target u t d ∧
            ModeVersion method d ctor back call ∧
            expectedMethodVerdict t = Script.scriptCheck flags coins i tx ∧
            ∀ scratch, (∃ v, writeReply scratch call = some v) ∧
              ∀ v, writeReply scratch call = some v →
                MethodWritten flags tx i coin hash left.data right.data ptr address method
                  s target u t d ctor back call scratch v ∧
                ∀ first second, ∃ start out,
                  ModeCountWritten method tx i hash left.data v start out first second ∧
                  InputSource tx.body i coin hash left.data out.mem ∧
                  CheckCaller flags left.data right.data s out.mem ∧
                  readLE out.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachMethodDecision_of_weight flags weight member ordered selected spent seq pk size same
      strict good
  have limits := Spend.TxLimits.of_weight weight member
  have bound := (seq.bounds left (by simp)).2
  refine ⟨loaded, path.extend ?_⟩
  intro ptr address s invoke result target invoked actual u _ _ _ reached
  obtain ⟨got, t, d, branch, _, agrees⟩ := reached
  have eq := Option.some.inj (branch.entry.reached.last.symm.trans last)
  subst got
  obtain ⟨ctor, back, call, entered⟩ := branch.callVersion regular size bound
  refine ⟨t, d, ctor, back, call, branch, entered, agrees, ?_⟩
  intro scratch
  obtain ⟨existsReply, all⟩ := branch.writeVersion entered limits selected size bound scratch
  refine ⟨existsReply, ?_⟩
  intro v reply
  have version := all v reply
  refine ⟨version, ?_⟩
  intro first second
  obtain ⟨start, out, count⟩ := version.writeCount limits selected size bound first second
  exact ⟨start, out, count, version.countSource count limits selected size bound,
    version.countCaller count good⟩

/-- Any choice of writer scratch memories gives a reached comparison
and count return for the same input. The restored context contains
the exact signing prefix through the input count. -/
theorem existsMethodCount_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (last : left.data.getLast? = some method)
    (regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i))
    (scratch first second : Memory) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ptr address s target u t d ctor back call v start out,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        MethodWritten flags tx i coin hash left.data right.data ptr address method
          s target u t d ctor back call scratch v ∧
        ModeCountWritten method tx i hash left.data v start out first second ∧
        expectedMethodVerdict t = Script.scriptCheck flags coins i tx ∧
        out.pc = coreAMD64SignatureHashBase + Eval.LegacyHash.countResume method ∧
        InputSource tx.body i coin hash left.data out.mem ∧
        CheckCaller flags left.data right.data s out.mem ∧
        readLE out.mem (checkerSP + 184) 8 = Eval.Consensus.argument flags ∧
        readLE out.mem (writerContext + 96) 8 =
          word (Core.Legacy.inputPrefix tx.body method.toUInt32).length ∧
        Core.Sha.Buffered out.mem writerContext
          ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash left.data) tx.body i
            method.toUInt32).take (Core.Legacy.inputPrefix tx.body method.toUInt32).length) := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachMethodCount_of_weight flags weight member ordered selected spent seq pk size same
      strict good last regular
  obtain ⟨ptr, address, s, target, u, reached, t, d, ctor, back, call, _, _, agrees, all⟩ :=
    path.reached
  obtain ⟨⟨v, reply⟩, after⟩ := all scratch
  obtain ⟨version, more⟩ := after v reply
  obtain ⟨start, out, count, source, caller, saved⟩ := more first second
  exact ⟨loaded, ptr, address, s, target, u, t, d, ctor, back, call, v, start, out,
    reached, version, count, agrees, count.result.1, source, caller, saved,
    count.preimage source.valid⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
