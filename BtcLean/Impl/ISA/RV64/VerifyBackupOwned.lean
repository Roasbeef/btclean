import BtcLean.Impl.ISA.RV64.VerifyBackupInputs

/-!
  # Ownership of the RV64 P2PKH backup

  The caller, active array and both payloads fit below the backup.
  Each backup allocation is separate from the other two, so
  ordinary destruction can release them in order.

  Checked claims:
  * The two saved payloads have separate storage and exact capacities.
  * The outer allocation is separate from both payloads and all lower bytes.
  * The installed slots contain the signature followed by the key.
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
open SequencePool (headers)
variable {ptr address : Word} {sig key : List UInt8}

open StackItems

/-- The backup leaves every lower allocation available to the locking interpreter. -/
def below (a : Word) : Prop := a.toNat < backup.toNat

/-- The two separate buffers in the order used by the vector destructor. -/
def savedItems (sig key : List UInt8) : Items :=
  [(buffer backup, sig), (buffer (backup + 24), key)]

/-- The verifier owns the two-element saved stack at offset 80. -/
structure BackupStack (m : Memory) (sig key : List UInt8) : Prop where
  /-- The verifier records two occupied slots and no spare capacity. -/
  header : Output.Header m (sp + 80) backup (backup + 48) (backup + 48)
  /-- The whole array is separate from earlier allocations and saved items. -/
  slots : Heap.Fresh (withItems below (savedItems sig key)) permissions.readable
    permissions.writable 0 0 backup 48
  /-- The payloads have the ownership required for ordered release. -/
  owned : Owned below permissions.readable permissions.writable (savedItems sig key)
  /-- Each vector holds the original bytes with exact capacity. -/
  entries : Contents m backup (savedItems sig key)

private theorem arrayBefore (h : BackupSlot slot) :
    ∀ x, (x - backup).toNat < 48 → x.toNat < (buffer slot).toNat := by
  intro x hx
  have hi := (SequencePool.region backupSpace.2.1.1 hx).2
  exact hi.trans_le (by rcases h with rfl | rfl <;> decide)

/-- Both buffer requests satisfy the same freshness and ownership
requirements as ordinary insertion into an allocated stack. -/
theorem backupOwned (pos : 0 < sig.length) (small : sig.length ≤ 520)
    (nonempty : 0 < key.length) (bound : key.length ≤ 520) :
    Owned below permissions.readable permissions.writable (savedItems sig key) ∧
    Heap.Fresh (withItems below (savedItems sig key)) permissions.readable
      permissions.writable 0 0 backup 48 := by
  have one : BackupSlot backup := .inl rfl
  have two : BackupSlot (backup + 24) := .inr rfl
  have init : Heap.Fresh (withItems below []) permissions.readable permissions.writable
      0 0 backup 48 := by rw [withItems_nil]; exact backupSpace
  have first := one.space small
  obtain ⟨owner, slots⟩ := Owned.appendWithArray Owned.nil pos init
    (restrictFresh first (by
      rw [withItems_nil]
      intro x hx
      exact hx.elim (fun lo => lt_of_lt_of_le lo (by decide)) (arrayBefore one x)))
  apply owner.appendWithArray nonempty slots
  refine restrictFresh (two.space bound) ?_
  rw [withItems_append, withItems_nil]
  intro x hx
  rcases hx with (lo | left) | head
  · exact lt_of_lt_of_le lo (by decide)
  · have hi := (SequencePool.region first.2.1.1 left).2
    exact hi.trans_le (by
      change 0x4300400 + sig.length ≤ 0x4300800
      omega)
  · exact arrayBefore two x head

/-- After installation the exact original items and all allocation
rights are available in the same memory. -/
theorem backupStack (pos : 0 < sig.length) (small : sig.length ≤ 520)
    (nonempty : 0 < key.length) (bound : key.length ≤ 520)
    (header : Output.Header m (sp + 80) backup (backup + 48) (backup + 48))
    (left : Output.Holds m backup (buffer backup) (buffer backup + word sig.length) sig)
    (right : Output.Holds m (backup + 24) (buffer (backup + 24))
      (buffer (backup + 24) + word key.length) key) :
    BackupStack m sig key := by
  obtain ⟨owned, slots⟩ := backupOwned pos small nonempty bound
  refine ⟨header, slots, owned, ?_⟩
  intro i hi
  change i < 2 at hi
  interval_cases i
  · exact left
  · exact right

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
