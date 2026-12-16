import BtcLean.Impl.ISA.X86.VerifyUnlockDisposeReturn
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerVerdict

/-!
  # From a copied signature to a rejected x86-64 Script call

  EvalChecksig returns success with a separate Boolean result byte.
  CHECKSIG consumes its two inputs and pushes the empty result.
  VerifyScript reports error 2 and releases its remaining allocation.

  Checked claims:
  * Every zero return through the reached hash invocation gives
    the same false item and a checked public return.
  * The concrete witness resumes at the original link with a zero
    result register and the error recorded in the caller's slot.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word}
  {v u entry z back t d y q : State}
  {tx : Tx} {i : Nat} {coin : Coin} {method : UInt8}

variable {fresh : Word} {call result : State}

/-- A rejected verifier result continues from the same checked
hash call through the locking interpreter to the public return. -/
def RejectedAfter [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word)
    (method : UInt8) (v u t y : State) (verdict : Bool) : Prop :=
  ∀ z, VerifyFailed y z → ∃ r,
    FalseEval hash signature key ptr address array v u r
      (some (RejectedCopy hash signature key ptr address array method v u t z)) ∧
    ThroughStack permissions live respond coreAMD64VerifyScriptBase sp array 4 [] r
      (Decided registers live r.mem sp 0x6000 0x5000 2 verdict)

/-- A failed verifier call releases the local copy, restores its checker,
and yields the false CHECKSIG stack item and ordinary verifier rejection. -/
theorem LegacyHashReturn.reject
    (h : LegacyHashReturn tx i coin hash signature key ptr address array method v u t d y)
    (equal : AtEqualVerify (supplied := Core.Legacy.caller tx i coin)
      hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (good : Spend.HasKeyShape key) :
    RejectedAfter (supplied := Core.Legacy.caller tx i coin)
      hash signature key ptr address array method v u t y false := by
  let _ := Core.Legacy.caller tx i coin
  intro z failed
  obtain ⟨_, _, returned⟩ := h.rejected failed size bound good
  obtain ⟨_, exit⟩ := returned.leave size
  obtain ⟨_, consumed⟩ := exit.consume size
  obtain ⟨_, pushed⟩ := consumed.checked equal size
  obtain ⟨r, eval⟩ := pushed.exit size
  exact ⟨r, eval, eval.finish size⟩

/-- The retired CHECKSIG path, the final array deletion and the actual
public RET reach the original caller with zero and SCRIPT_ERR_EVAL_FALSE. -/
def PublicRejection [supplied : Core.CallerMemory (BitVec 64)]
    (hash signature key : List UInt8) (ptr address array : Word)
    (method : UInt8) (v u t z out : State) : Prop :=
  ∃ r s back,
    FalseEval hash signature key ptr address array v u r
      (some (RejectedCopy hash signature key ptr address array method v u t z)) ∧
    CheckedTrace permissions r s ∧ s.pc = coreAMD64VerifyScriptBase + 750 ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4 [] s back ∧
    Returns permissions back (· = out) ∧
    Decided registers live r.mem sp 0x6000 0x5000 2 false out

/-- Every admissible verifier failure admits the concrete checked
return at the same public link with error 2 and zero in RAX. -/
theorem RejectedAfter.witness [supplied : Core.CallerMemory (BitVec 64)]
    (h : RejectedAfter hash signature key ptr address array method v u t y false)
    (failed : VerifyFailed y z) :
    ∃ out, PublicRejection hash signature key ptr address array method v u t z out ∧
      out.pc = 0x5000 ∧ out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 := by
  obtain ⟨r, ran, s, back, path, pc, deleted, before, out, trace, dec, step, done⟩ := h z failed
  exact ⟨out, ⟨r, s, back, ran, path, pc, deleted,
    ⟨before, out, trace, dec, step, rfl⟩, done⟩, done.1, done.2.2.2.1,
    done.2.2.2.2.1 (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
