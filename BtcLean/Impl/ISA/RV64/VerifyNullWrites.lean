import BtcLean.Impl.ISA.RV64.VerifyInitialWritten
import BtcLean.Impl.ISA.RV64.VerifyNullInstall
import BtcLean.Impl.ISA.RV64.VerifyBackupWrites

/-!
  # The main RV64 stack survives installation of the saved pair

  Checked claims:
  * The original two headers, the null slot and the key survive the copy.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {m heap : Memory} {xs : List UInt8}
open VerifySequenceFixture (live kept)
open SequencePool (headers)
open SequencePool (payload)

/-- Creating the backup only modifies the saved slots and the two
verifier spill areas. The original null slot and key are still usable. -/
theorem BackupWrites.nullActive (effect : BackupWrites m heap)
    (stack : ItemStack permissions live m sp (headers 2) 2 [(0, []), (payload 1, xs)])
    (second : BackupItem m (headers 2 + 24) (payload 1) xs) :
    ItemStack permissions live heap sp (headers 2) 2 [(0, []), (payload 1, xs)] := by
  have frame : Span live sp 720 := kept (by decide)
  have slots : DisjointRead sp 720 (headers 2) 48 := stack.apart frame
  have empty : DisjointRead sp 720 (headers 2) 24 :=
    by simpa using slots.field 0 24 (by decide)
  have safe : DisjointRead backup 3072 (headers 2) 24 :=
    EngineWitness.separate (by decide) (by decide) (.inr (by decide))
  have two := effect.item second (slots.field 24 24 (by decide))
    ((stack.owned.fresh (by simp) second.pos).apart frame).flip
  refine { stack with header := stack.header.after ?_, entries := ?_ }
  · obtain ⟨_, _, spill, copy, install⟩ := effect
    have gap : DisjointRead (sp + 80) 24 (sp + 56) 24 := DisjointRead.atOffsets _ (by decide)
    have lowGap : DisjointRead sp 24 (sp + 56) 24 :=
      EngineWitness.separate (by decide) (by decide) (.inl (by decide))
    intro i hi
    exact (install _ _ (gap.field i 8 hi)).trans
      ((copy _ _ ((backupApart.field 56 24 (by decide)).field i 8 hi)).trans
        (spill _ _ (lowGap.field i 8 hi)))
  intro i hi
  change i < 2 at hi
  interval_cases i
  · have one : Output.Header heap (headers 2) 0 0 0 := by
      obtain ⟨_, _, spill, copy, install⟩ := effect
      have short : DisjointRead sp 24 (headers 2) 24 :=
        fun i hi => le_trans (by decide : 24 ≤ 720) (empty i hi)
      apply stack.entries.head.1.after
      intro j hj
      exact (install _ _ ((empty.storeField 80 24 (by decide)).field j 8 hj)).trans
        ((copy _ _ (safe.field j 8 hj)).trans (spill _ _ (short.field j 8 hj)))
    exact ⟨one, by simp⟩
  · exact two.holds

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
