import BtcLean.Impl.ISA.X86.VerifyNullHashFrame
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupShaWrite

/-!
  # The actual SHA input above a null signature

  Only the third occupied slot supplies bytes. Its readable range
  is separate from the temporary digest and caller scratch.

  Checked claims:
  * The SHA writer reads the exact copied key with its measured length.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {key sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

variable {array fresh : Word} {back dst : State}

/-- The copied key supplies the exact digest input without reading the null header's data. -/
theorem nullShaInput (pos : 0 < key.length)
    (stack : ItemStack permissions live t.mem sp array 4 [(0, []), (keySlot, key), (fresh, key)])
    (slot : t.regs 13 = array + 48)
    (during : Span live sp 2640)
    (space : StackCopy.DataAllocation
      (withRegion (withItems live [(0, []), (keySlot, key), (fresh, key)]) array 96)
      permissions (reader 20) 20) : ShaInput permissions sp (reader 20) fresh key t := by
  obtain ⟨contents, owned, slots⟩ := stack.storage
  have item := owned.tail.tail.head pos
  have source := itemSpan owned (ptr := fresh) (bytes := key) (by simp) pos
  exact ⟨by rw [slot]; exact slots.1.2.1.field 48 24 (by decide),
    by rw [slot]; exact contents 2 (by simp), item.1.2.1, item.2.2.2.1,
    space.apart (source.mono fun _ h => .inl h),
    (item.apart (StackItems.prior _ during)).flip⟩

/-- Write sees the exact key bytes, with scratch disjoint from the entire input. -/
theorem nullWriterInput (step : WriteAt fresh key back dst)
    (src : ShaInput permissions sp (reader 20) fresh key dst)
    (stack : ItemStack permissions live dst.mem sp array 4
      [(0, []), (keySlot, key), (fresh, key)])
    (bounds : 0 < key.length ∧ key.length ≤ 520) : WriterInput key dst := by
  have length : (dst.regs 2).toNat = key.length := by
    rw [step.length, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨bounds, length, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step.src]
    exact src.fits
  · rw [step.src, length]
    exact src.access
  · rw [step.src]
    exact src.source.2
  · rw [step.receiver]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [step.receiver, step.src]
    exact src.frame.storeField 1488 104 (by decide)
  · rw [step.src]
    exact src.gap
  rw [step.top, step.src]
  exact ((stack.storage.2.1.tail.tail.head bounds.1).apart
    (Core.StackItems.prior _ (held (by decide)))).flip

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
