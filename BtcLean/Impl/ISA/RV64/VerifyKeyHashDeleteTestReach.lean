import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteView
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReach

/-!
  # The first RV64 comparison against the encoded signature

  The first pending range has width zero. The scan still performs a
  checked move and updates the count before any byte comparison.

  Checked claims:
  * Every matching pair reaches the first pattern test with the original inputs.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first comparison uses the original locking program and push
at offset zero, with no output bytes or deletions so far. -/
theorem reachDeleteTest {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ data t b out a test,
        BuiltPush hash signature.data key.data ptr address array data s t b out ∧
        AtDelete array out a ∧ DeleteSteps a test ∧ Framed a.mem test.mem deleteScratch 336 ∧
        test.pc = coreRV64FindAndDeleteBase + 198 ∧
        DeleteRegs a.regs test.regs (lockAt 0) 0 0 ∧
        DeleteView hash signature.data [] data a.regs 0 test.mem) := by
  apply (reachDeleteLoop seq pk size matchKey).extend
  rintro ptr address array s _ ⟨data, t, b, out, a, loop, h, call, path, frame, start⟩
  obtain ⟨test, run, same, pc, regs, view⟩ := start.first size
  exact ⟨data, t, b, out, a, test, h, call, (DeleteSteps.checked path).trans run,
    deleteFrames frame same, pc, regs, view⟩

/-- There is a concrete path to the pattern test before the first
opcode for every matching two-push pair. -/
theorem existsDeleteTest {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash) :
    ∃ ptr address array s data t b out a test,
      BuiltPush hash signature.data key.data ptr address array data s t b out ∧
      AtDelete array out a ∧ DeleteSteps a test ∧ Framed a.mem test.mem deleteScratch 336 ∧
      test.pc = coreRV64FindAndDeleteBase + 198 ∧ DeleteRegs a.regs test.regs (lockAt 0) 0 0 ∧
      DeleteView hash signature.data [] data a.regs 0 test.mem :=
  (reachDeleteTest seq pk size matchKey).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
