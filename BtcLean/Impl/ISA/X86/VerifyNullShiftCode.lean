import BtcLean.Impl.ISA.X86.VerifyNullInsertCode
import BtcLean.Impl.ISA.X86.VerifyUnlockSigShift

/-!
  # The null-signature caller and the copy import

  The caller retains a null signature and a separately allocated public key.

  Checked claims:
  * The current image and slot still identify the actual memmove import.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

/-- The original loader still identifies the same concrete memmove
jump after the two script executions and the hash operations. -/
theorem NullSource.memmove [supplied : Core.CallerMemory (BitVec 64)] (source : NullSource hash
  m) (size : hash.length = 20) :
    Memmove.Resolved permissions 0 move m := by
  obtain ⟨sig, _, _, _, lock, keep⟩ := source
  obtain ⟨_, image, ex, access, slot, low⟩ :=
    SequencePool.supply ((Spend.keyHashLength size).le.trans (by decide))
  have same := Core.SplitScript.frame (memory (Script.payToPubKeyHashScript hash)) sig
  have kept : ∀ a n, External a n →
      readLE m a n = readLE (Split.memory sig (Script.payToPubKeyHashScript hash)) a n :=
    fun a n safe => (keep a n safe).trans (lock.frame.1 a n safe.1)
  have gap : External (0 + coreAMD64MemmoveSlot) 8 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  exact ⟨externalCode kept (same.mapped (Core.SplitScript.apart (by decide)) image)
      ex (held (by decide)), ex, access,
    (kept _ _ gap).trans ((same _ _ (Core.SplitScript.apart (by decide))).trans slot), low⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
