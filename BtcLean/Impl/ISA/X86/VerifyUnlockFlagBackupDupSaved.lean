import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDupSource
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDupRuntime
import BtcLean.Impl.ISA.X86.VerifyUnlockHashLayout

/-!
  # The verifier's saved stack after OP_DUP

  The handler's writes touch the scratch area, a temporary and
  the main vector header. Its allocation services protect the
  backup interval as well as the original two payloads.

  Checked claims:
  * The P2SH bit and all saved header words are unchanged.
  * The enabled branch retains both independently allocated copies.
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

open StackItems (Items withItems)
open VerifyWitness (low)

variable {flags : Script.Flags} {signature key : List UInt8} {m out : Memory} {items : Items}

/-- The handler effects keep the selector, all three saved
pointers and the two saved items independently of the active stack. -/
theorem SavedCopy.afterDup (h : SavedCopy flags signature key m)
    (effects : Eval.Dup.Effects (withItems reserved items) low sp (sp + 1984#64) m out) :
    SavedCopy flags signature key out := by
  have lowRead : ∀ (a : Word) (k : Nat), a.toNat + k ≤ 0x4000000 →
      DisjointRead (low + 16) 120 a k → DisjointRead (sp + 736#64) 24 a k →
      DisjointRead (sp + 1984#64) 24 a k → readLE out a k = readLE m a k :=
    fun _ _ fit => effects _ _ (StackItems.prior _ (reserved.low (held fit)))
  refine ⟨?_, ?_, fun bit => (h.2.2 bit).preserve ?_⟩
  · rw [lowRead _ _ (by decide)]
    · exact h.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · refine h.2.1.after ?_
    intro i hi
    apply effects _ _
      ((StackItems.prior _ (reserved.low (held (by decide) :
        Span live (sp + 2016) 24))).field i 8 hi)
    all_goals
      exact DisjointRead.field (base := sp + 2016) (n := 24)
        (separate (by decide) (by decide) (by decide)) i 8 hi
  intro a k area gap
  apply effects _ _ (StackItems.prior _ area)
  all_goals exact gap _ _ (held (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
