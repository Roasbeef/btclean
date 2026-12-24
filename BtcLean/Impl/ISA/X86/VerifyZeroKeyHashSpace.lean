import BtcLean.Impl.ISA.X86.VerifyNullHashSpace
import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashImages
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupHashSpace

/-!
  # Digest space beside the empty-key stack

  OP_DUP left no temporary payload. The digest may reuse reader slot
  20 without aliasing the three active slots, the four-slot
  allocation or the P2SH backup interval.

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

open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open Core.SequencePool (reader reader_fresh)
open StackItems (withRegion withItems)

variable {flags : Script.Flags} {sig hash signature : List UInt8} {address : Word}
  {m : Memory} {items : StackItems.Items}

/-- The reserved digest buffer is fresh outside all four
slots, all three active items and the saved stack. -/
theorem ZeroKeyAtHash.space (h : ZeroKeyAtHash flags m sig hash signature s t u v) :
    StackCopy.DataAllocation (digestKeep reserved (zeroKeyItems signature ++ [(0, [])]))
      permissions (reader 20) 20 := by
  have earlier := h.1.copy.earlier
  have below := earlier.belowReader (count := 4) (by simp) (by decide)
  have fresh := reader_fresh (cap := 0) (n := 20) access below
    (by decide) (by decide) (by decide)
  exact ((extendedItems _).region (Core.SequencePool.headers 4) 96).alloc fresh (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
