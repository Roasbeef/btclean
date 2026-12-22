import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSigCall
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBooleanExit

/-!
  # Both flagged P2PKH outcomes at OP_EQUALVERIFY

  The EQUALVERIFY Boolean is produced and consumed within the
  comparison continuation. The digest decides which path runs.
  The caller supplies no equality hypothesis or verdict.

  Checked claims:
  * A mismatch returns to VerifyScript +523 with status 11 and result zero.
  * A match reaches EvalChecksig with the original checker and all flag bits.
  * Each outcome preserves the actual invocation and its conditional copy.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages

variable {hash : List UInt8}
  {call result target invoked out entry : State}

variable {input : TxIn} {coin : Coin} {left right : Script.Token}

/-- A single comparison state produces the checked Boolean test
and the actual successor chosen by the two compared byte strings. -/
def Consumed [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature key : List UInt8) (ptr address : Word) (s target u done : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ t, BooleanTest hash signature key array ptr address target u t ∧
    Original flags signature key s t.mem ∧
    if Hash160.hash160 key = hash then
      ∃ checked entry, Matched flags signature key array ptr address s target t checked ∧
        SigInvocation flags hash signature key ptr address s checked entry done
    else Rejected flags signature key array ptr address s t done

/-- The same reached state preserves the original caller. Equality
delivers the exact flag word and checker at EvalChecksig. Inequality
returns false to VerifyScript with error 11 and restored registers. -/
def AfterEqual (flags : Script.Flags) (hash signature key : List UInt8) (s done : State) : Prop :=
  Original flags signature key s done.mem ∧
    if Hash160.hash160 key = hash then
      done.pc = coreAMD64EvalCheckSigBase ∧
      done.regs 9 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      readLE done.mem (done.regs 4 + 8) 8 = registers 8
    else
      done.pc = coreAMD64VerifyScriptBase + 523 ∧ GetOp.Restored s.regs done.regs ∧
      done.regs 0 = 0 ∧ readLE done.mem (registers 9) 4 = 11

/-- From the installed VerifyScript entry, every permitted comparison
reaches the CHECKSIG call on equality or returns error 11 on inequality.
The reached states all retain the original flags, witness pointer and backup. -/
theorem verifyCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
        ∃ done, Consumed flags hash left.data right.data ptr address s target u done ∧
          AfterEqual flags hash left.data right.data s done := by
  intro supplied
  apply (compareCommitment m empty flags seq pk size).extend
  intro ptr address s call result target invoked out u site released original _
  obtain ⟨t, test, saved⟩ := testBoolean site released original size
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  by_cases same : Hash160.hash160 right.data = hash
  · obtain ⟨checked, pass⟩ := test.pass released handler saved size same
    obtain ⟨entry, dispatched⟩ := pass.dispatch released.earlier handler size
    obtain ⟨done, invoked⟩ := dispatched.invoke size
    refine ⟨done, ⟨t, test, saved, ?_⟩, invoked.caller, ?_⟩
    · rw [ite_eq_left same]
      exact ⟨checked, entry, pass, invoked⟩
    rw [ite_eq_left same]
    exact ⟨invoked.pc, invoked.mask, invoked.checker⟩
  obtain ⟨done, failed⟩ := test.fail handler size saved same
  refine ⟨done, ⟨t, test, saved, ?_⟩, failed.caller, ?_⟩
  · rw [ite_eq_right same]
    exact failed
  rw [ite_eq_right same]
  exact ⟨failed.pc, failed.restored, failed.result, failed.status⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
