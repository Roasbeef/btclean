import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralPath

/-!
  # Flagged P2PKH through the 20-byte commitment push

  The caller fixes both scripts and the flag word. Each of the
  four hash services may choose its own scratch. The literal
  comparison operands retain their exact script origins.

  Checked claims:
  * The checked path reaches a four-item active stack on both P2SH branches.
  * The upper operands are the key's HASH160 and selected commitment.
  * The original consensus flags and conditional saved stack survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

variable {input : TxIn} {coin : Coin} {left right : Script.Token} {hash : List UInt8}

/-- The two complete pushes and P2PKH script reach the actual
four-slot stack immediately before the comparison iteration. -/
theorem pushCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ThroughHash flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun ptr address s call result ended =>
        ∃ checked, LiteralPath flags hash left.data right.data ptr address s ended checked ∧
          PushedCommitment hash left.data right.data ptr address (Core.SequencePool.headers 4)
            (Core.SequencePool.payload 2) call result checked := by
  intro supplied
  apply (stackHash m empty flags seq pk size).extend
  intro ptr address s t u v back call done ripemd fourth fin result ended path writer sha ripe
    _ published _
  have source := literalSource seq pk size (published.external path writer sha ripe)
  have caller := published.caller path writer sha ripe
  obtain ⟨checked, pushed⟩ := published.literal source caller size
  exact ⟨checked, pushed, pushed.pushed published⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
