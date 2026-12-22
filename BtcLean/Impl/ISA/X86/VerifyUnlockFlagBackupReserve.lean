import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDispatch
import BtcLean.Impl.ISA.X86.VerifyUnlockSource

/-!
  # Keeping the saved P2SH region live through the locking script

  The second interpreter may resize its active array. Include the
  backup interval among its protected bytes, even on the branch
  where the verifier left the saved header empty.

  Checked claims:
  * Both original payloads and their slots are separate from the saved region.
  * A write that preserves this region keeps the complete saved stack.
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

open StackItems (withItems withRegion)
open Core.SequencePool (Earlier)

variable {flags : Script.Flags} {signature key : List UInt8} {address : Word}
  {m out : Memory} {items : StackItems.Items}

/-- Live caller memory and the separate 4 KiB backup interval. -/
def reserved := withRegion live vector 4096

/-- The extended live set contains all earlier caller spans. -/
theorem reserved.low {a : Word} {k : Nat} (area : Span live a k) : Span reserved a k :=
  area.mono fun _ h => .inl h

/-- The entire reserved backup region avoids the two earlier
payloads and the original caller. -/
theorem reserved.fresh (prior : Earlier live items) (depth : items.length = 2) :
    StackCopy.DataAllocation (withItems live items) permissions vector 4096 := by
  apply Core.SequencePool.space access (by decide) (by decide) (by decide)
  intro x lo _ hx
  have less := prior x hx
  rw [depth] at less
  exact (not_le.mpr (lt_of_lt_of_le less (by decide))) lo

/-- The old array and both active payloads remain owned on
extending the live set with the backup interval. -/
theorem reserved.main (prior : Earlier live items)
    (depth : items.length = 2)
    (stack : MainStack permissions live m sp (Core.SequencePool.headers 2) 2 items) :
    MainStack permissions reserved m sp (Core.SequencePool.headers 2) 2 items := by
  refine ⟨stack.nonempty, stack.fits, stack.header, stack.storage.1,
    stack.storage.2.1.extended (fresh prior depth), ?_⟩
  rw [reserved, StackItems.withItems_region]
  exact StackItems.extendFresh stack.storage.2.2 (separate (by decide) (by decide) (by decide))

private theorem inside {x : Word} (hx : ¬occupied vector x) : (x - vector).toNat < 4096 := by
  rw [BitVec.toNat_sub]
  change ¬(x.toNat < 0x4580000 ∨ 0x4581000 ≤ x.toNat) at hx
  change (2 ^ 64 - 0x4580000 + x.toNat) % 2 ^ 64 < 4096
  omega

/-- The saved ownership proof bounds both payloads within the
backup interval. Preserving reads there keeps both represented items. -/
theorem Stored.preserve (h : Stored m signature key)
    (keep : ∀ a k, Span reserved a k →
      (∀ b j, Span live b j → DisjointRead b j a k) →
      readLE out a k = readLE m a k) : Stored out signature key := by
  obtain ⟨contents, own, slots⟩ := h
  have area : Span reserved vector 4096 := StackItems.regionSpan live (by decide)
  refine ⟨contents.after (StackItems.headersOfReads ?_) ?_, own, slots⟩
  · intro i k hi
    have le : i + k ≤ 48 := hi
    exact keep _ _ (area.field i k (by omega)) fun _ _ span =>
      (slots.apart (StackItems.prior _ (initial span))).flip.field i k hi
  intro a bytes member i hi
  have alloc := own.fresh member
  have span : Span reserved a bytes.length :=
    alloc.1.2.2.mono fun _ h => .inr (inside h)
  have eq := keep _ _ (span.field i 1 (by omega)) fun _ _ low =>
    (alloc.apart (initial low)).flip.field i 1 (by omega)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
