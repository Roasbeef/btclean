import BtcLean.Impl.ISA.X86.VerifyNullBuiltPush

/-!
  # The one-byte search pattern for a null P2PKH signature

  The full prefix ends when the linked signature builder returns to EvalChecksig.

  Checked claims:
  * The search script contains OP_0 and the original output script still holds all 25 bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature

variable {hash key : List UInt8} {array : Word} {flags : Script.Flags}
  {s t u v entry z out x y start done last origin target : State}
  {m : Memory}

/-- A hash match followed by the linked helper and builder leaves the
null-vector call and both script objects in the same execution. -/
def NullConstructed [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash key : List UInt8) (origin target u last : State) : Prop :=
  let array := Core.SequencePool.headers 4
  ∃ before checked entry start t done,
    NullBooleanTest hash key array target u before ∧
    NullMatched flags key array origin target before checked ∧
    NullSigInvocation flags hash key origin checked entry start ∧
    NullBuiltPush flags hash key array origin start t done last

/-- A matching OP_0 and public-key input builds the exact one-byte
script at the helper, for every permitted earlier service reply. -/
theorem constructNullPush {input : TxIn} {coin : Coin} {right : Script.Token}
    (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val right)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    NullThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash right.data fun origin target u =>
        ∃ last, NullConstructed flags hash right.data origin target u last := by
  intro supplied
  apply (verifyNullCommitment m empty flags seq pk size).extend
  intro s call result target invoked out u _ _ _ reached
  obtain ⟨start, ⟨before, test, _, _, decided⟩, _⟩ := reached
  rw [ite_eq_left same] at decided
  obtain ⟨checked, entry, pass, actual⟩ := decided
  obtain ⟨t, done, last, made⟩ := actual.build size
  exact ⟨last, before, checked, entry, start, t, done, test, pass, actual, made⟩

/-- One actual comparison path returns from the builder with the
single-byte OP_0 pattern and the original 25-byte locking script. -/
theorem existsNullPush {input : TxIn} {coin : Coin} {right : Script.Token}
    (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val right)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ s target u last, ReachedNullComparison flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash right.data s target u ∧
      NullConstructed flags hash right.data s target u last ∧
      Core.ScriptRange last.mem pushObject (pushObject + word 1) [0] ∧
      Core.ScriptRange last.mem (helperSP + 48) (helperSP + 73)
        coin.output.scriptPubKey.code.val := by
  intro supplied
  obtain ⟨s, target, u, reached, last, made⟩ :=
    (constructNullPush m empty flags seq pk size same).reached
  refine ⟨s, target, u, last, reached, made, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, built⟩ := made
  rw [pk]
  exact ⟨built.pushed.returned.bytes, built.pushed.locking.2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
