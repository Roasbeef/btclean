import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupShaWrite

/-!
  # The empty SHA input above a signature and an empty key

  The third slot has a null pointer and equal bounds. The writer gets
  a zero length, so it reads no payload.

  Checked claims:
  * The selected header is the empty item at the third slot.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open StackItems (Items withItems withRegion Contents Backed restrictFresh headersOfReads)
open Eval.Payload.Initial (zeroKeyItems)
open Eval.Hash

set_option maxRecDepth 65536

variable {t : State} {signature : List UInt8} {array : Word}

/-- The third header supplies the empty digest input. -/
theorem zeroKeyShaInput
    (stack : ItemStack permissions live t.mem sp array 4 (zeroKeyItems signature ++ [(0, [])]))
    (slot : t.regs 13 = array + 48) : ShaInput permissions sp (reader 20) 0 [] t := by
  obtain ⟨contents, _, slots⟩ := stack.storage
  have none {q : Prop} {i : Nat} (hi : i < 0) : q := absurd hi (Nat.not_lt_zero i)
  exact ⟨by rw [slot]; exact slots.1.2.1.field 48 24 (by decide),
    by rw [slot]; exact contents 2 (show 2 < 3 by decide),
    ⟨by decide, fun _ hi => none hi⟩, by decide, fun _ hi => none hi, fun _ hi => none hi⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
