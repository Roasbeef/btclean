import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigestSingle
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigestAgreement

/-!
  # The flagged signing decision and missing-output SINGLE return

  Follow the selected comparison through the actual SignatureHash
  branch. On a missing-output SINGLE the callee needs no writer calls.
  Its return restores the checker and the same invocation's saved data.

  Checked claims:
  * All admitted comparisons take the branch selected by the input and method.
  * The missing-output path returns the constant digest and retains the caller.
  * The expected verification result at that return agrees with Script.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash : List UInt8}

open BtcLean.Secp256k1
open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

variable {method : UInt8}

/-- Every admitted comparison on the loaded, matching input reaches
the linked choice between writing the special digest and serializing
the selected transaction. -/
theorem reachMethodDecision_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ThroughCompare flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
          ∃ method t d,
            MethodDecision flags tx i coin hash left.data right.data ptr address method
              s target u t d ∧
            d.pc = coreAMD64SignatureHashBase +
              (if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i
                then 2143 else 171) ∧
            expectedMethodVerdict t = Script.scriptCheck flags coins i tx := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachMethodHash_of_weight flags weight member ordered selected spent seq pk size same
      strict good
  refine ⟨loaded, path.extend ?_⟩
  intro ptr address s call result target invoked out u _ _ _ reached
  obtain ⟨method, t, entry, agrees⟩ := reached
  obtain ⟨d, branch⟩ := entry.branch (Spend.TxLimits.of_weight weight member) selected
  exact ⟨method, t, d, branch, branch.choice.pc, agrees⟩

/-- A missing-output SINGLE takes the short path for every admitted
reply sequence. The checked hash return supplies the expected verdict
using the original flags and witness. -/
theorem reachMethodOne_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (last : left.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ThroughCompare flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
          ∃ t d y, MethodDigest flags tx i coin hash left.data right.data ptr address method
              s target u t d d y ∧
            expectedDigestVerdict y = Script.scriptCheck flags coins i tx := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachMethodDecision_of_weight flags weight member ordered selected spent seq pk size same
      strict good
  refine ⟨loaded, path.extend ?_⟩
  intro ptr address s call result target invoked out u _ _ _ reached
  obtain ⟨got, t, d, branch, _⟩ := reached
  have eq := Option.some.inj (branch.entry.reached.last.symm.trans last)
  subst got
  obtain ⟨y, ret⟩ := branch.returnOne size (seq.bounds left (by simp)).2 good single missing
  exact ⟨t, d, y, ret, ret.agrees weight member ordered selected spent seq pk size same
    strict good⟩

/-- The same reached input, comparison and SignatureHash entry give a
finite return to the checker with the independent constant digest and
the original caller. The expected test at the return agrees with Script. -/
theorem existsMethodOne_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) (last : left.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ptr address s target u t d y,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address s target u ∧
        MethodDigest flags tx i coin hash left.data right.data ptr address method
          s target u t d d y ∧
        Returns permissions t (· = y) ∧ y.pc = coreAMD64CheckECDSASignatureBase + 393 ∧
        ShaReply.argument y.mem (y.regs 0) 32 = Script.Sighash.one.bytes ∧
        CheckCaller flags left.data right.data s y.mem ∧
        expectedDigestVerdict y = Script.scriptCheck flags coins i tx := by
  intro supplied
  obtain ⟨loaded, path⟩ :=
    reachMethodOne_of_weight flags weight member ordered selected spent seq pk size same
      strict good last single missing
  obtain ⟨ptr, address, s, target, u, reached, t, d, y, ret, agrees⟩ := path.reached
  refine ⟨loaded, ptr, address, s, target, u, t, d, y, reached, ret, ret.returns.2,
    ret.checker.1, ?_, ret.caller, agrees⟩
  rw [ret.digest, Script.Sighash.legacy_single_bug _ _ single missing]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
