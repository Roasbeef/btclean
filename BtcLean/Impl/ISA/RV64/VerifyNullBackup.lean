import BtcLean.Impl.ISA.RV64.VerifyBackupOwned
import BtcLean.Impl.ISA.RV64.VerifyInitialUnlock
import BtcLean.Impl.ISA.RV64.VerifyBackupNullPair

/-!
  # The saved RV64 null-signature pair

  Checked claims:
  * The backup owns its outer array and the saved key allocation.
  * Its first header remains null and both occupied entries are readable.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {m : Memory} {slot : Word}
variable {key : List UInt8}
open StackItems

/-- The null signature and the separately allocated saved key. -/
def nullItems (key : List UInt8) : Items :=
  [(0, []), (buffer (backup + 24), key)]

/-- The saved two-element stack contains just one allocated payload. -/
structure NullBackup (m : Memory) (key : List UInt8) : Prop where
  /-- The verifier has exactly two occupied slots. -/
  header : Output.Header m (sp + 80) backup (backup + 48) (backup + 48)
  /-- The slots avoid both the original memory and the saved key. -/
  slots : Heap.Fresh (withItems below (nullItems key)) permissions.readable
    permissions.writable 0 0 backup 48
  /-- Only the key needs a payload release. -/
  owned : Backed below permissions.readable permissions.writable (nullItems key)
  /-- The actual saved headers point to the original values. -/
  entries : Contents m backup (nullItems key)

/-- The occupied slots and the key allocation form a complete backup,
without reserving a payload buffer for the first item. -/
theorem nullBackup (pos : 0 < key.length) (bound : key.length ≤ 520)
    (header : Output.Header m (sp + 80) backup (backup + 48) (backup + 48))
    (left : Output.Header m backup 0 0 0)
    (right : Output.Holds m (backup + 24) (buffer (backup + 24))
      (buffer (backup + 24) + word key.length) key) :
    NullBackup m key := by
  have second : BackupSlot (backup + 24) := .inr rfl
  have init : Heap.Fresh (withItems below [(0, [])]) permissions.readable permissions.writable
      0 0 backup 48 := by rw [Eval.Payload.Initial.withZero]; exact backupSpace
  have fresh : Heap.Fresh (withRegion (withItems below [(0, [])]) backup 48)
      permissions.readable permissions.writable 0 0 (buffer (backup + 24)) key.length := by
    rw [Eval.Payload.Initial.withZero]
    refine restrictFresh (second.space bound) ?_
    rintro x (low | slot)
    · exact lt_of_lt_of_le low (by decide)
    exact (SequencePool.region backupSpace.2.1.1 slot).2.trans_le (by decide)
  obtain ⟨owned, slots⟩ := Backed.zero.appendWithArray pos init fresh
  refine ⟨header, slots, owned, ?_⟩
  intro i hi
  change i < 2 at hi
  interval_cases i
  · exact ⟨left, by simp [nullItems]⟩
  · exact right

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
