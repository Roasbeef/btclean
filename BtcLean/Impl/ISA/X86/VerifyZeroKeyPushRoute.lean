import BtcLean.Impl.ISA.X86.VerifyItemBuiltPush
import BtcLean.Impl.ISA.X86.VerifySavedPairPushRoute
import BtcLean.Impl.ISA.X86.VerifyZeroKeyCheckCaller
import BtcLean.Impl.ISA.X86.VerifyZeroKeyBuilder
import BtcLean.Impl.ISA.X86.VerifyZeroKeyVerifyPath
import BtcLean.Impl.ISA.X86.VerifyItemHeaderKeeps

/-!
  # The signature push of a matching empty key

  The comparison has consumed the hash of the empty byte vector.
  The builder serializes the signature for FindAndDelete.

  Checked claims:
  * Every matching comparison returns from the builder at +539.
  * The original caller and both items survive the serialization.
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

variable {hash signature : List UInt8} {array : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

variable {input : TxIn} {coin : Coin} {left token : Script.Token}

/-- One matched comparison supplies the actual signature invocation,
its completed builder path and the original caller at the return. -/
def ZeroKeyPushRoute [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature : List UInt8) (buffer : Word)
    (s target u last : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ before checked entry call t done,
    ZeroKeyBooleanTest hash signature array target u before ∧
    ZeroKeyMatched flags signature array s target before checked ∧
    ZeroKeySigInvocation flags hash signature s checked entry call ∧
    ItemBuiltPush hash signature [] (signatureSlot signature) 0 array buffer call t done last ∧
    ZeroKeyCheckCaller flags signature s last.mem ∧
    last.regs 13 = (Spend.coreFlagWord flags).zeroExtend 64

/-- Every admitted matching invocation reaches EvalChecksig with
the canonical push of the same signature, its original flag word,
both active operands and the saved caller still intact. -/
theorem reachZeroKeyPush (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun s target u =>
        ∃ buffer last,
          ZeroKeyPushRoute flags hash token.data buffer s target u last := by
  intro supplied
  apply (verifyZeroKeyCommitment m empty flags seq pk size).extend
  intro s call result target invoked out u _ released _ reached
  obtain ⟨start, ⟨before, test, _, _, decided⟩, _⟩ := reached
  rw [ite_eq_left same] at decided
  obtain ⟨checked, entry, pass, actual⟩ := decided
  obtain ⟨_, _, _, _, _, limit, _⟩ := seq
  obtain ⟨t, builder⟩ := actual.builder size
  obtain ⟨z, first⟩ := builder.insert size limit
  obtain ⟨back, marker⟩ := first.complete size limit
  obtain ⟨y, header⟩ := marker.complete size limit
  obtain ⟨x, cap⟩ := header.capacity limit
  obtain ⟨buffer, done, last, built⟩ := header.build cap released.earlier rfl size limit
  exact ⟨buffer, last, before, checked, entry, start, t, done, test, pass, actual, built,
    actual.locals.after built.keeps, built.pushed.returned.mode.2.trans actual.mask⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
