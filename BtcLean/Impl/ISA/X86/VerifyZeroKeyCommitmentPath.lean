import BtcLean.Impl.ISA.X86.VerifyZeroKeyLiteralPath
import BtcLean.Impl.ISA.X86.VerifyUnlockScriptSource

/-!
  # Pushing the P2PKH literal above an empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The same two scripts reach the literal with separate digest and commitment buffers.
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

variable {input : TxIn} {coin : Coin} {left token : Script.Token} {hash : List UInt8}

/-- The signature, the empty key and the P2PKH script reach the actual
four-slot stack immediately before the comparison iteration. -/
theorem pushZeroKeyCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush input.scriptSig.code.val token op)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ZeroKeyThroughHash flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash token.data fun s call result ended =>
        ∃ checked, ZeroKeyLiteralPath flags hash token.data s ended checked ∧
          ZeroKeyCommitment hash token.data (Core.SequencePool.headers 4)
            (Core.SequencePool.payload 2) call result checked := by
  intro supplied
  apply (stackHashZeroKey m empty flags seq pk size).extend
  intro s t u v back call done ripemd fourth fin result ended path writer sha ripe
    _ published _
  have source : Source hash ended.mem := scriptSource pk size fun a n gap =>
    published.external path writer sha ripe a n gap
  have caller := published.caller path writer sha ripe
  obtain ⟨checked, pushed⟩ := published.literal source caller size
  exact ⟨checked, pushed, pushed.pushed published⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
