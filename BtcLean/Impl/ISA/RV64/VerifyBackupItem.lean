import BtcLean.Impl.ISA.RV64.VerifyBackupCode

/-!
  # Reading one owned RV64 unlocking item

  A slot and its payload must both precede the backup region.
  The payload address is the one held by the original slot.

  Checked claims:
  * Both pointer fields and all input bytes survive a disjoint write.
  * Completing one backup iteration leaves the next source available.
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

/-- The source slot and its complete payload may be read during a copy. -/
structure BackupItem (m : Memory) (src buf : Word) (xs : List UInt8) : Prop where
  /-- There is a nonempty allocation to copy. -/
  pos : 0 < xs.length
  /-- The script element fits the consensus bound. -/
  bound : xs.length ≤ 520
  /-- The source vector is readable. -/
  read : Span permissions.readable src 24
  /-- Its pointers have natural alignment. -/
  align : src.toNat % 8 = 0
  /-- The original buffer contains a readable byte for every element. -/
  input : Span permissions.readable buf xs.length
  /-- The source slot ends before the destination allocation. -/
  header : src.toNat + 24 ≤ backup.toNat
  /-- The payload also ends before the destination allocation. -/
  bytes : buf.toNat + xs.length ≤ backup.toNat
  /-- Both the bounds and the byte values agree with the original item. -/
  holds : Output.Holds m src buf (buf + word xs.length) xs

/-- A disjoint write leaves a readable item unchanged. -/
theorem BackupItem.after (item : BackupItem m src buf xs) (change : Framed m heap a n)
    (header : DisjointRead a n src 24) (bytes : DisjointRead a n buf xs.length) :
    BackupItem heap src buf xs :=
  { item with holds := ⟨item.holds.1.after (fun i hi => change _ _ (header.field i 8 hi)),
      fun i hi => (change.byte bytes hi).trans (item.holds.2 i hi)⟩ }

/-- The complete backup area is separate from each original item. -/
theorem BackupItem.stored (item : BackupItem m src buf xs)
    (change : Framed m heap backup 3072) : BackupItem heap src buf xs :=
  item.after change (EngineWitness.separate (by decide) item.read.1 (.inr item.header))
    (EngineWitness.separate (by decide) item.input.1 (.inr item.bytes))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
