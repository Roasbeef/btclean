import BtcLean.Impl.ISA.Core.LegacyResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacySingle

/-!
  # RV64 checker operands after SignatureHash

  The return instruction hands the checker a digest pointer. Its saved
  registers still point at the local public key and the shortened
  signature vector. Read the next signature test from these three
  locations without consulting the transaction again.

  Checked claims:
  * The returned digest and both local copies survive at the checker.
  * The expected test on these memory bytes equals the Script verdict.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536


open Core.Legacy (caller)
open Script.Sighash (isSingle)

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {hash signature key : List UInt8}
  {method : UInt8} {s t u v w : State}

open VerifySequencePool (respond move)
open VerifySequenceFixture (readable writable)
open Tokenizer (Keeps)

open Core.SequencePool (signatureBuffer)

variable [supplied : Core.CallerMemory (BitVec 64)] {digest : Hash256}

/-- The linked checker can resume at its post-hash instruction with the
local key, shortened vector, digest and still-live interpreter inputs. -/
structure CheckerResumed (hash signature key : List UInt8) (ptr address array : Word)
    (r q : Nat → Word) (digest : Hash256) (t : State) : Prop where
  /-- Control is at the checker instruction following the call. -/
  pc : t.pc = coreRV64CheckECDSASignatureBase + 316
  /-- The stack, platform registers and unspilled words keep their values. -/
  live : CheckerLive q t.regs
  /-- The original operands, script and local key remain intact. -/
  memory : CheckerMemory hash signature key ptr address array r q t.mem
  /-- The saved registers name the checker, both local copies, script and result. -/
  locals : t.regs 8 = 0x4800 ∧ t.regs 9 = deleteFrame + 8 ∧
    t.regs 19 = checkFrame + 56 ∧ t.regs 21 = hashResult ∧ t.regs 22 = checkedKey
  /-- The vector start and capacity remain fixed after shortening. -/
  shorter : Core.Output.Holds t.mem (t.regs 9) signatureBuffer
    (signatureBuffer + word signature.length) signature.dropLast
  /-- The ABI returns the expected result buffer. -/
  result : t.regs 10 = hashResult
  /-- Reading the actual result pointer gives the complete digest. -/
  bytes : ShaReply.argument t.mem (t.regs 10) 32 = digest.bytes

/-- The hash return contract restores the checker's live state for
each supported key shape and every bounded signature. -/
theorem HashPost.resume (h : HashPost t u digest)
    (call : AtSignatureHash hash signature key ptr address array r q method s t)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key) (bound : signature.length ≤ 520) :
    CheckerResumed hash signature key ptr address array r q digest u := by
  obtain ⟨_, top, gp, tp, checker, vec, _, script, cell, dst, pub, _, a, b, c, d⟩ := h.restored
  obtain ⟨old, ptrEq, vecEq, scriptEq, resultEq, keyEq⟩ := call.liveAt
  have localVec := vec.trans vecEq
  have width := keyCopyLength shape
  refine ⟨h.pc, ?_, h.frame.checker call.memory size (by omega),
    ⟨checker.trans ptrEq, localVec, script.trans scriptEq, dst.trans resultEq, pub.trans keyEq⟩,
    ?_, h.result, h.digest⟩
  · rw [CheckerLive, top, cell, gp, tp, a, b, c, d]
    exact old
  rw [localVec]
  exact h.frame.shortened call.fields call.payload bound

omit supplied in
/-- The expected ECDSA check reads the key, signature and digest solely
from their post-return addresses. -/
def returnedTest (t : State) : Bool :=
  Core.Legacy.Readback.resultTest t.mem (t.regs 22) (t.regs 9) (t.regs 10)

/-- With the legacy digest in memory, testing these three operands
gives the clear-flags Script verdict for the selected input. -/
theorem CheckerResumed.test {coins : List Coin} {sig pub : Script.Token}
    (h : CheckerResumed hash sig.data pub.data ptr address array r q
      (Script.Sighash.legacy (Spend.keyHashCode hash sig.data) tx i method.toUInt32) t)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (shape : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some method) :
    returnedTest t = Script.scriptCheck .none coins i tx := by
  rw [returnedTest, h.locals.2.2.2.2]
  exact Core.Legacy.Readback.resultTest_eq ordered selected spent seq pk size same shape last
    h.memory.bytes.contents h.shorter h.bytes

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
