import BtcLean.Impl.ISA.X86.VerifySavedPairBuiltPush

/-!
  # The matching flagged caller at the builder's public return

  The capacity branch is decided by the actual signature length.
  A long signature additionally requires the measured successful
  malloc reply. The two representations return to EvalChecksig
  +539 before FindAndDelete or any encoding verdict.

  Checked claims:
  * All earlier hash and comparison choices lead to an exact signature push.
  * The return has the original flag word, caller and active vectors.
  * The same entry admits a concrete checked builder return.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

variable {input : TxIn} {coin : Coin} {left right : Script.Token}

/-- One matched comparison supplies the actual signature invocation,
its completed builder path and the original caller at the return. -/
def PushRoute [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature key : List UInt8) (ptr address buffer : Word)
    (s target u last : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ before checked entry call t done,
    BooleanTest hash signature key array ptr address target u before ∧
    Matched flags signature key array ptr address s target before checked ∧
    SigInvocation flags hash signature key ptr address s checked entry call ∧
    BuiltPush hash signature key ptr address array buffer call t done last ∧
    CheckCaller flags signature key s last.mem ∧
    last.regs 13 = (Spend.coreFlagWord flags).zeroExtend 64

/-- Every admitted matching invocation reaches EvalChecksig with
the canonical push of the same signature, its original flag word,
both active operands and the saved caller still intact. -/
theorem reachPush (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
        ∃ buffer last,
          PushRoute flags hash left.data right.data ptr address buffer s target u last := by
  intro supplied
  apply (reachHeader m empty flags seq pk size same).extend
  intro ptr address s call result target invoked out u _ released _ reached
  obtain ⟨x, before, checked, entry, start, t, z, back, y, test, pass, actual, header, cap, _⟩ :=
    reached
  obtain ⟨nonempty, limit⟩ := seq.bounds left (by simp)
  obtain ⟨buffer, done, last, built⟩ := header.build cap released.earlier rfl size nonempty limit
  exact ⟨buffer, last, before, checked, entry, start, t, done, test, pass, actual, built,
    actual.locals.after built.keeps, built.pushed.returned.mode.2.trans actual.mask⟩

/-- For each matching invocation there is a concrete return at
EvalChecksig +539 carrying the flag word and exact push bytes. -/
theorem existsPush (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ ptr address s target u buffer last,
      PushRoute flags hash left.data right.data ptr address buffer s target u last ∧
      last.pc = coreAMD64EvalCheckSigBase + 539 ∧
      last.regs 13 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      Core.ScriptRange last.mem buffer (buffer + word (Script.pushEncoding left.data).length)
        (Script.pushEncoding left.data) := by
  intro supplied
  obtain ⟨ptr, address, s, target, u, buffer, last, reached⟩ :=
    (reachPush m empty flags seq pk size same).witness
  refine ⟨ptr, address, s, target, u, buffer, last, reached, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, built, _, mask⟩ := reached
  exact ⟨built.pushed.returned.pc, mask, built.pushed.returned.bytes⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
