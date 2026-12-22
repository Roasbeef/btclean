import BtcLean.Impl.ISA.RV64.VerifyBackupPool
import BtcLean.Impl.ISA.RV64.VerifyCopySlot
import BtcLean.Impl.ISA.RV64.VerifyCopyResponse

/-!
  # Storage for the RV64 two-element stack backup

  The live image and both unlocking payloads precede the backup.
  Each slot has a private buffer large enough for a full Script
  element. Reading either slot requires no assumptions about the
  address returned by the other allocation.

  Checked claims:
  * The backup array and each buffer occupy readable, writable heap storage.
  * Neither the header nor its payload can overwrite earlier objects.
  * Completing a slot preserves every read outside the backup area.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}

/-- Only the two reached destination slots are supported. -/
def BackupSlot (slot : Word) : Prop := slot = backup ∨ slot = backup + 24

/-- Both allocated headers fit in one fresh 48-byte array. -/
theorem backupSpace :
    Heap.Fresh (fun x => x.toNat < backup.toNat) permissions.readable
      permissions.writable 0 0 backup 48 :=
  SequencePool.space VerifySequencePool.access (by decide) (by decide) (by decide)
    (fun _ lo _ => Nat.not_lt.mpr lo)

/-- Each valid buffer request fits in its own region beyond the array. -/
theorem BackupSlot.space (h : BackupSlot slot) (bound : n ≤ 520) :
    Heap.Fresh (fun x => x.toNat < (buffer slot).toNat) permissions.readable
      permissions.writable 0 0 (buffer slot) n := by
  apply SequencePool.space VerifySequencePool.access _ _ _ (fun _ lo _ => Nat.not_lt.mpr lo)
  · rcases h with rfl | rfl <;> decide
  · rcases h with rfl | rfl
    · change 0x4300400 + n ≤ 0x90000000
      omega
    · change 0x4300800 + n ≤ 0x90000000
      omega
  · rcases h with rfl | rfl <;> decide

/-- Both 24-byte slots are writable and eight-byte aligned. -/
theorem BackupSlot.write (h : BackupSlot slot) :
    Span permissions.writable slot 24 ∧ slot.toNat % 8 = 0 := by
  rcases h with rfl | rfl
  · exact ⟨by simpa using backupSpace.2.1.field 0 24 (by decide), by decide⟩
  · exact ⟨backupSpace.2.1.field 24 24 (by decide), by decide⟩

/-- Earlier objects are disjoint from the new slot and its payload. -/
theorem BackupSlot.before (h : BackupSlot slot) (bound : n ≤ 520)
    {k : Nat} (early : a.toNat + k ≤ backup.toNat) :
    DisjointRead slot 24 a k ∧ DisjointRead (buffer slot) n a k := by
  have hi : a.toNat + k ≤ 2 ^ 64 := early.trans (by decide)
  constructor
  · exact EngineWitness.separate h.write.1.1 hi (.inr (early.trans (by
      rcases h with rfl | rfl <;> decide)))
  · exact EngineWitness.separate (h.space bound).2.1.1 hi (.inr (early.trans (by
      rcases h with rfl | rfl <;> decide)))

/-- The published header and payload are disjoint. -/
theorem BackupSlot.apart (h : BackupSlot slot) (bound : n ≤ 520) :
    DisjointRead (buffer slot) n slot 24 :=
  EngineWitness.separate (h.space bound).2.1.1 h.write.1.1
    (.inr (by rcases h with rfl | rfl <;> decide))

/-- The new slot and its payload together stay within the backup region. -/
theorem BackupSlot.frame (h : BackupSlot slot) (bound : n ≤ 520)
    (effect : ∀ a k, DisjointRead slot 24 a k → DisjointRead (buffer slot) n a k →
      readLE heap a k = readLE m a k) :
    Framed m heap backup 3072 := by
  intro a k gap
  rcases h with rfl | rfl
  · exact effect a k (by simpa using gap.storeField 0 24 (by decide))
      (gap.storeField 1024 n (by omega))
  · exact effect a k (gap.storeField 24 24 (by decide)) (gap.storeField 2048 n (by omega))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
