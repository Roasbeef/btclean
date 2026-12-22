import BtcLean.Impl.ISA.RV64.VerifyBackupInputs

/-!
  # Keeping the RV64 backup live during the locking interpreter

  The ordinary allocator places payloads in the low heap, arrays
  above them and reader buffers higher still. The saved stack fits
  between the last possible array and the first reader. Reserve
  that space even on the branch which leaves it empty.

  Checked claims:
  * Extending the live set retains the original two stack entries.
  * The enlarged region still fits the reader and payload reservations.
  * No ordinary header allocation overlaps the saved stack.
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
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

/-- The second interpreter protects all ordinary caller bytes as
well as the entire reserved backup region. -/
def lockLive : Word → Prop := withRegion live backup 3072

/-- The locking call preserves all bytes that the first call preserves. -/
theorem moreLive (x : Word) (h : live x) : lockLive x := .inl h

/-- The backup interval is strictly above the largest possible
header allocation, and ends before the reader pool. -/
theorem backupRegion {x : Word} (h : (x - backup).toNat < 3072) :
    0x4300000 ≤ x.toNat ∧ x.toNat < 0x4400000 := by
  have bounds := SequencePool.region (by decide : backup.toNat + 3072 ≤ 2 ^ 64) h
  change 0x4300000 ≤ x.toNat ∧ x.toNat < 0x4300000 + 3072 at bounds
  omega

/-- Every ordinary header allocation is separate from the saved stack. -/
theorem backupHeaders (bound : count ≤ 2000) :
    DisjointRead backup 3072 (headers count) (24 * count) := by
  have addr := SequencePool.headers_nat bound
  apply EngineWitness.separate (by decide) (by omega)
  right
  change _ ≤ 0x4300000
  omega

/-- The backup region is separate from all original caller data
and both previously allocated payloads. -/
theorem backupFresh (early : Earlier live items) (small : items.length ≤ 1000) :
    Heap.Fresh (withItems live items) permissions.readable permissions.writable
      0 0 backup 3072 := by
  apply SequencePool.space access (by decide) (by decide) (by decide)
  intro x lo _ held
  have := early x held
  change 0x4300000 ≤ x.toNat at lo
  omega

/-- All occupied slots and their original allocations survive the
extension of the live set at the first locking handler. -/
theorem protectedEntries (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000)
    (h : Eval.Payload.Sequence.Inherited permissions live m r items (headers count) count) :
    Eval.Payload.Sequence.Inherited permissions lockLive m r items (headers count) count := by
  obtain ⟨pos, fits, header, ⟨entries, owned, slots⟩, position, marker⟩ := h
  refine ⟨pos, fits, header, ⟨entries, owned.extended (backupFresh early small), ?_⟩,
    position.mono moreLive, marker.mono moreLive⟩
  rw [lockLive, StackItems.withItems_region]
  exact StackItems.extendFresh slots (backupHeaders bound)

/-- All active items, the saved stack and the current array end
before the first possible temporary reader buffer. -/
theorem belowReader (early : Earlier live items) (small : items.length ≤ 1000)
    (bound : count ≤ 2000) :
    ∀ x, protect lockLive items (headers count) count x → x.toNat < 0x4400000 := by
  intro x hx
  rw [protect, lockLive, StackItems.withItems_region] at hx
  rcases hx with (old | added) | slot
  · exact early.belowReader small bound x (.inl old)
  · exact (backupRegion added).2
  · exact (SequencePool.in_headers bound slot).2

/-- The original payload pool still has its next free slot with
the saved stack included in the allocator's live bytes. -/
theorem retainBackup (early : Earlier live items) (small : cap ≤ 520) :
    Reserved items.length (retain lockLive items (reader cap) cap) := by
  rintro x (((old | added) | data) | payload)
  · exact early.reserve small x (.inl (.inl old))
  · exact .inr ⟨le_trans (by decide : 0x4200000 ≤ 0x4300000) (backupRegion added).1,
      (backupRegion added).2.trans_le (by decide)⟩
  · exact early.reserve small x (.inl (.inr data))
  · exact early.reserve small x (.inr payload)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
