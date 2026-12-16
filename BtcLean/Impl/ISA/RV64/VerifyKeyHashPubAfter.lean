import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubResult
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubReject
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyReached
import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseReturn

/-!
  # The RV64 public rejection after an actual verifier failure

  Keep the checker and helper entries joined to the hash return.
  This lets any failed verifier return resume the same interpreter,
  including both operand releases and the final stack destruction.

  Checked claims:
  * The failed checker bit reaches the actual interpreter result slot.
  * The public caller receives zero with error two after the last delete.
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

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (signatureBuffer headers reader)
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Verify (child)

variable {a b c out x y z : State} {n : Nat}

open BtcLean.Impl.ISA.SpendImages
open Core.Legacy (caller)
open BtcLean.Secp256k1
open VerifySequenceFixture (live regs)
open Tokenizer (Keeps)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sig pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {encode : Point → Vector UInt8 64} {verdict : Bool}

/-- The public return uses the same input and signature allocation
as the checker invocation. Both client return instructions occur before
the false byte is consumed and the interpreter releases its operands. -/
def RejectedAfter [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word) (t w x : State)
    (verdict : Bool) : Prop :=
  ∀ v p y, AtPubParse key x v p → PubFailed x v y →
    ∃ u z out, CheckerRelease signature.length w.regs y u ∧ HelperReturned false t u z ∧
      FalseOutput hash signature key ptr address array z out ∧
      Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase sp array 4 [] out
        (fun final => final.pc = regs 1 ∧ GetOp.Restored regs final.regs ∧
          final.regs 10 = (if verdict then 1 else 0) ∧
          (readLE final.mem 0x4000 4).truncate 32 = 2 ∧
          Keeps live (storeLE 4 out.mem 0x4000 2) final.mem)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached checker and hash call suffice to finish any verifier
rejection through the actual helper, interpreter and public returns. -/
theorem AtChecker.rejectedAfter
    (checker : AtChecker hash signature key ptr address array s t w)
    (grant : CheckerAllocated hash signature key ptr address array t.regs w a)
    (copy : CheckerTransferred hash signature key ptr address array t.regs w.regs a b)
    (call : AtSignatureHash hash signature key ptr address array t.regs w.regs method b c)
    (post : HashPost c x digest)
    (start : CheckerResumed hash signature key ptr address array t.regs w.regs digest x)
    (size : hash.length = 20) (pos : 0 < signature.length) (bound : signature.length ≤ 520)
    (arr : array = headers 4) : RejectedAfter hash signature key ptr address array t w x false := by
  subst array
  intro v p y h failed
  obtain ⟨u, z, release, ret, result⟩ := h.result checker grant copy call post start size pos bound
    failed.pc failed.restored failed.frame false failed.result
  obtain ⟨out, exit⟩ := result.reject size
  exact ⟨u, z, out, release, ret, exit, exit.finish size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
