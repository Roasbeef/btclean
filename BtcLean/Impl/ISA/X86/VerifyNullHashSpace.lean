import BtcLean.Impl.ISA.X86.VerifyNullHashImages
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashSpace

/-!
  # Digest space beside the occupied null stack

  The DUP temporary has been released. The digest may reuse
  reader slot 20 without aliasing the three active slots,
  the four-slot allocation or the P2SH backup interval.

  Checked claims:
  * The 20-byte slot is available with the full backup interval protected.
  * Its freshness also supplies the existing three-item hash contracts.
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

open Core.SequencePool (reader reader_fresh)
open StackItems (withRegion withItems)

variable {flags : Script.Flags} {sig hash signature key : List UInt8} {address : Word}
  {m : Memory} {items : StackItems.Items}

/-- The reserved digest buffer is fresh outside all four
slots, all three active items and the saved stack. -/
theorem NullAtHash.space (h : NullAtHash flags m sig hash key s t u v) :
    StackCopy.DataAllocation (digestKeep reserved (active 0 keySlot [] key))
      permissions (reader 20) 20 := by
  have earlier := h.1.copy.earlier
  have below := earlier.belowReader (count := 4) (by simp) (by decide)
  have fresh := reader_fresh (cap := 0) (n := 20) access below
    (by decide) (by decide) (by decide)
  exact ((extendedItems _).region (Core.SequencePool.headers 4) 96).alloc fresh (by decide)

/-- The guard on the saved region can be forgotten when applying
a stack lemma that mentions only the active caller. -/
theorem activeNullOnly
    (stack : ItemStack permissions reserved m sp (Core.SequencePool.headers 4) 4 items) :
    ItemStack permissions live m sp (Core.SequencePool.headers 4) 4 items :=
  ⟨stack.nonempty, stack.fits, stack.header, stack.storage.1,
    stack.storage.2.1.restrict (fun _ h => .inl h),
    StackItems.restrictFresh stack.storage.2.2
      (fun _ => StackItems.mono (fun _ h => .inl h))⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
