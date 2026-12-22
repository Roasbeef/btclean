import BtcLean.Impl.ISA.X86.VerifyNullLiteralPath

/-!
  # OP_0 and a key through the P2PKH literal push

  The null signature stays in the original first slot. The key has separate storage.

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

variable {input : TxIn} {coin : Coin} {left right : Script.Token} {hash : List UInt8}

/-- OP_0, the key and P2PKH script reach the actual
four-slot stack immediately before the comparison iteration. -/
theorem pushNullCommitment (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val right)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    NullThroughHash flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash right.data fun s call result ended =>
        ∃ checked, NullLiteralPath flags hash right.data s ended checked ∧
          NullCommitment hash right.data (Core.SequencePool.headers 4)
            (Core.SequencePool.payload 2) call result checked := by
  intro supplied
  apply (stackHashNull m empty flags seq pk size).extend
  intro s t u v back call done ripemd fourth fin result ended path writer sha ripe
    _ published _
  have source : NullSource hash ended.mem := by
    have lock := path.1.lock
    rw [pk] at lock
    refine ⟨input.scriptSig.code.val, flags, right.data, s, lock, ?_⟩
    intro a n gap
    have before := published.external path writer sha ripe a n gap.outer
    rw [pk] at before
    exact before.trans (lock.frame.1 a n gap.1).symm
  have caller := published.caller path writer sha ripe
  obtain ⟨checked, pushed⟩ := published.literal source caller size
  exact ⟨checked, pushed, pushed.pushed published⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
