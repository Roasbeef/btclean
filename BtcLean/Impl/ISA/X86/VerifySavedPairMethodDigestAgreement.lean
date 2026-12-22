import BtcLean.Impl.ISA.X86.VerifySavedPairMethodDigest

/-!
  # Readback of the flagged verdict at the digest return

  The hash call has returned actual digest bytes. The ECDSA test and
  witness condition here are functional readbacks at the checker.
  Execution of the verifier and its caller is a separate claim.

  Checked claims:
  * The expected test at the return agrees with Script for the same input and flags.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open Core.Legacy (image)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word}
  {flags : Script.Flags} {origin target u t d r y : State}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8}

open BtcLean.Secp256k1

variable {block : BtcLean.Block} {coins : List Coin} {left right : Script.Token}

/-- Combine the expected test on the returned digest and restored
operands with the actual flag bits and witness cursors at the checker. -/
def expectedDigestVerdict (y : State) : Bool :=
  let w := readLE y.mem (sp + 1952#64) 8
  let mask := (readLE y.mem (checkerSP + 184) 8).truncate 32
  returnedTest y && (mask &&& 2048 == 0 || readLE y.mem w 8 == readLE y.mem (w + 8) 8)

/-- The digest and the restored operands give the same expected test
as the original flagged request. The witness condition is unchanged. -/
theorem MethodDigest.agrees
    (h : MethodDigest flags tx i coin hash left.data right.data ptr address method
      origin target u t d r y)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (good : Spend.HasKeyShape right.data) :
    expectedDigestVerdict y = Script.scriptCheck flags coins i tx := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have entry := h.decision.entry
  have frame := h.decision.frame h.changes
  have test : returnedTest y = Script.scriptCheck .none coins i tx :=
    Core.Legacy.Readback.resultTest_eq ordered selected spent seq pk size same good
      entry.reached.last h.keyBytes h.shorter h.digest
  rw [← entry.agrees weight member ordered selected spent seq pk size same strict good,
    expectedDigestVerdict, expectedMethodVerdict]
  rw [test, entry.test weight member ordered selected spent seq pk size same good,
    frame (sp + 1952#64) 8 (separate (by decide) (by decide) (by decide)),
    (entry.witnessHeader size).1, h.saved.1, entry.caller.2,
    frame Core.SequenceWitness.address 8 (separate (by decide) (by decide) (by decide)),
    frame (Core.SequenceWitness.address + 8) 8 (separate (by decide) (by decide) (by decide))]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
