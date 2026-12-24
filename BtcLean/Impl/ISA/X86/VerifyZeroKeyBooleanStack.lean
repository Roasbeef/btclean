import BtcLean.Impl.ISA.X86.VerifyZeroKeyBooleanFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupBooleanStack

/-!
  # The operand slots during Boolean publication

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The exact Boolean result occupies the third slot and keeps both earlier slots.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {t u v : State} {ptr : Word}

variable {hash signature : List UInt8} {address array fresh a : Word} {out w alloc : State}

open Core.StackItems (headersOfReads regionSpan)

/-- The original two headers, their contents, ownership and full
four-slot allocation all survive the EQUALVERIFY result write. -/
theorem BooleanStep.pairZeroKey (h : BooleanStep hash [] array u w alloc t)
    (old : ZeroKeyOperands hash signature array fresh v out u) :
    Eval.Payload.Initial.Entries permissions live t.mem array 4 (zeroKeyItems signature) := by
  obtain ⟨contents, owned, slots⟩ := old.stack.storage
  refine ⟨contents.after (headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩
  · intro i k bound
    have small : i + k ≤ 48 := bound
    have fit : i + k ≤ 96 := by omega
    have scope : Span (releaseLive array (zeroKeyItems signature)) array 96 :=
      regionSpan _ slots.2.2.2.1.le
    refine h.keepZeroKey old (scope.field i k fit)
      ((old.stack.apart (held (by decide))).field i k fit) ?_
      ((old.stack.apart (held (by decide))).field i k fit)
    have prefixGap : DisjointRead (array + 48) 24 array 48 := by
      simpa using DisjointRead.atOffsets array (dst := 48) (src := 0) (width := 24)
        (count := 48) (by decide)
    exact prefixGap.field i k small
  intro a k span gap
  apply h.keepZeroKey old _ (gap _ _ (held (by decide))) _ (gap _ _ (held (by decide)))
  · apply Span.mono span
    intro x hx
    exact .inl (hx.imp_left Or.inl)
  exact (slots.apart span).storeField 48 24 (by decide)

/-- The interpreter's real main header describes three occupied
slots and capacity four, independent of the comparison. -/
theorem BooleanStep.headerZeroKey (h : BooleanStep hash [] array u w alloc t)
    (old : ZeroKeyOperands hash signature array fresh v out u) :
    Core.Output.Header t.mem (sp + 1984#64) array (array + 72) (array + 96) := by
  have link : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have base : DisjointRead (sp + 1992#64) 8 (sp + 1984#64) 8 :=
    separate (by decide) (by decide) (by decide)
  have limit : DisjointRead (sp + 1992#64) 8 (sp + 1984#64 + 16) 8 :=
    separate (by decide) (by decide) (by decide)
  have area : Span live (sp + 1984#64) 24 := held (by decide)
  have slots := ((old.stack.apart area).field 48 24 (by decide)).flip
  have scope : Span (releaseLive array (zeroKeyItems signature)) (sp + 1984#64) 24 :=
    area.mono fun _ live => .inl (.inl (.inl live))
  have first : readLE t.mem (sp + 1984#64) 8 = array :=
    (h.keepZeroKey old (by simpa using scope.field 0 8 (by decide))
      (by simpa using link.field 0 8 (by decide))
      (by simpa using slots.field 0 8 (by decide)) base).trans old.stack.header.1
  refine ⟨first, ?_, (h.keepZeroKey old (scope.field 16 8 (by decide))
    (link.field 16 8 (by decide)) (slots.field 16 8 (by decide)) limit).trans
    old.stack.header.2.2⟩
  rw [h.mem, placedBoolean, Eval.Equal.published, Btcd.RiscV.readLE_store64,
    BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
