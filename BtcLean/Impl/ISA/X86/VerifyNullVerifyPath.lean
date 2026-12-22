import BtcLean.Impl.ISA.X86.VerifyNullSigCall
import BtcLean.Impl.ISA.X86.VerifyNullBooleanExit

/-!
  # OP_EQUALVERIFY with the null-signature interpreter

  The null signature stays in the original first slot. The key has separate storage.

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

variable {input : TxIn} {coin : Coin} {left right : Script.Token}

/-- A single comparison state produces the checked Boolean test
and the actual successor chosen by the two compared byte strings. -/
def NullConsumed [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash key : List UInt8) (s target u done : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ t, NullBooleanTest hash key array target u t ∧
    NullOriginal flags key s t.mem ∧ NullSource hash t.mem ∧
    if Hash160.hash160 key = hash then
      ∃ checked entry, NullMatched flags key array s target t checked ∧
        NullSigInvocation flags hash key s checked entry done
    else NullRejected flags key array s t done

/-- The same reached state preserves the original caller. Equality
delivers the exact flag word and checker at EvalChecksig. Inequality
returns false to VerifyScript with error 11 and restored registers. -/
def NullAfterEqual (flags : Script.Flags) (hash key : List UInt8) (s done : State) : Prop :=
  NullOriginal flags key s done.mem ∧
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
theorem verifyNullCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val right)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    NullThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash right.data fun s target u =>
        ∃ done, NullConsumed flags hash right.data s target u done ∧
          NullAfterEqual flags hash right.data s done := by
  intro supplied
  apply (compareNullCommitment m empty flags seq pk size).extend
  intro s call result target invoked out u site released original _
  obtain ⟨t, test, saved⟩ := testNullBoolean site released original size
  obtain ⟨_, _, _, _, _, handler⟩ := site.prior.1
  have origin := (handler.loaded size test.reads).1
  by_cases same : Hash160.hash160 right.data = hash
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
