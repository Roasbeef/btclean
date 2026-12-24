import BtcLean.Impl.ISA.X86.VerifyZeroKeySigCall
import BtcLean.Impl.ISA.X86.VerifyZeroKeyBooleanExit

/-!
  # OP_EQUALVERIFY with the empty-key interpreter

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * Every comparison response yields the same status or the same helper arguments.
  * The locking caller and source are preserved on both branches.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages

variable {hash : List UInt8}
  {call result target invoked out entry : State}

variable {input : TxIn} {coin : Coin} {left token : Script.Token}

/-- A single comparison state produces the checked Boolean test
and the actual successor chosen by the two compared byte strings. -/
def ZeroKeyConsumed [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature : List UInt8) (s target u done : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ t, ZeroKeyBooleanTest hash signature array target u t ∧
    ZeroKeyOriginal flags signature s t.mem ∧ Source hash t.mem ∧
    if Hash160.hash160 [] = hash then
      ∃ checked entry, ZeroKeyMatched flags signature array s target t checked ∧
        ZeroKeySigInvocation flags hash signature s checked entry done
    else ZeroKeyRejected flags signature array s t done

/-- The same reached state preserves the original caller. Equality
delivers the exact flag word and checker at EvalChecksig. Inequality
returns false to VerifyScript with error 11 and restored registers. -/
def ZeroKeyAfterEqual (flags : Script.Flags) (hash signature : List UInt8) (s done : State) : Prop
    :=
  ZeroKeyOriginal flags signature s done.mem ∧
    if Hash160.hash160 [] = hash then
      done.pc = coreAMD64EvalCheckSigBase ∧
      done.regs 9 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      readLE done.mem (done.regs 4 + 8) 8 = registers 8
    else
      done.pc = coreAMD64VerifyScriptBase + 523 ∧ GetOp.Restored s.regs done.regs ∧
      done.regs 0 = 0 ∧ readLE done.mem (registers 9) 4 = 11

/-- From the installed VerifyScript entry, every permitted comparison
reaches the CHECKSIG call on equality or returns error 11 on inequality.
The reached states all retain the original flags, witness pointer and backup. -/
theorem verifyZeroKeyCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun s target u =>
        ∃ done, ZeroKeyConsumed flags hash token.data s target u done ∧
          ZeroKeyAfterEqual flags hash token.data s done := by
  intro supplied
  apply (compareZeroKeyCommitment m empty flags seq pk size).extend
  intro s call result target invoked out u site released original _
  obtain ⟨t, test, saved⟩ := testZeroKeyBoolean site released original size
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  have origin := (handler.loaded size test.reads).1
  by_cases same : Hash160.hash160 [] = hash
  · obtain ⟨checked, pass⟩ := test.pass released handler saved size same
    obtain ⟨entry, dispatched⟩ := pass.dispatch released.earlier handler size
    obtain ⟨done, invoked⟩ := dispatched.invoke size
    refine ⟨done, ⟨t, test, saved, origin, ?_⟩, invoked.caller, ?_⟩
    · rw [ite_eq_left same]
      exact ⟨checked, entry, pass, invoked⟩
    rw [ite_eq_left same]
    exact ⟨invoked.pc, invoked.mask, invoked.checker⟩
  obtain ⟨done, failed⟩ := test.fail handler size saved same
  refine ⟨done, ⟨t, test, saved, origin, ?_⟩, failed.caller, ?_⟩
  · rw [ite_eq_right same]
    exact failed
  rw [ite_eq_right same]
  exact ⟨failed.pc, failed.restored, failed.result, failed.status⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
