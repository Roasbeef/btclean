import BtcLean.Impl.ISA.X86.VerifyZeroKeyPushed
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralPath

/-!
  # The same execution places the literal above the signature, the empty key and its digest

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The placement preserves the P2SH branch, original flags and distinct live arrays.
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

open Core.SequencePool (Earlier)
open StackItems (Items withItems)

variable {flags : Script.Flags} {hash signature : List UInt8} {address : Word}
  {call result ended checked : State} {m out : Memory} {items : Items}

/-- The signature-check slots, their actual flag word and the
conditional saved stack retained from the same locking call. -/
structure ZeroKeyOriginal (flags : Script.Flags) (signature : List UInt8)
    (s : State) (m : Memory) : Prop where
  /-- The original invocation supplies the four input slots. -/
  inputs : Eval.InputSlots m sp data (s.regs 1) s.regs
  /-- The flag spill holds all consensus bits. -/
  flagsWord : (readLE m (sp + 104#64) 4).truncate 32 = Spend.coreFlagWord flags
  /-- The P2SH selector and conditional backup still match the unlocking pair. -/
  saved : ZeroKeySaved flags signature m
  /-- Both return frames retain their exact callers, arguments and guard words. -/
  caller : CallerFrame flags s m

/-- A transition preserving the literal's protected reads retains
the original signature-check inputs and conditional saved stack. -/
theorem ZeroKeyOriginal.after (h : ZeroKeyOriginal flags signature s m) (keep : LiteralKeeps m out)
    :
    ZeroKeyOriginal flags signature s out := by
  have slots := keep.inputs h.inputs
  exact ⟨slots, slots.2.2.2.trans (h.inputs.2.2.2.symm.trans h.flagsWord), keep.savedZeroKey
      h.saved,
    keep.caller h.caller⟩

/-- The four active slots are outside the reserved interval,
as are all their currently occupied slots. -/
theorem zeroKeyMainFour (earlier : Earlier live items) (depth : items.length = 4)
    (stack : ItemStack permissions live m sp (Core.SequencePool.headers 4) 4 items) :
    ItemStack permissions reserved m sp (Core.SequencePool.headers 4) 4 items := by
  have space : StackCopy.DataAllocation (withItems live items) permissions vector 4096 := by
    apply Core.SequencePool.space access (by decide) (by decide) (by decide)
    intro x lo _ hx
    have less := earlier x hx
    rw [depth] at less
    exact (not_le.mpr (lt_of_lt_of_le less (by decide))) lo
  refine ⟨stack.nonempty, stack.fits, stack.header, stack.storage.1,
    stack.storage.2.1.extended space, ?_⟩
  rw [reserved, StackItems.withItems_region]
  exact StackItems.extendFresh stack.storage.2.2 (separate (by decide) (by decide) (by decide))

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The literal follows the reached digest publication and leaves
the four active operands and conditional saved pair intact. -/
def ZeroKeyLiteralPath (flags : Script.Flags) (hash signature : List UInt8)
    (s ended checked : State) : Prop :=
  let items := hashItems (signatureSlot signature) 0 (Core.SequencePool.payload 2) signature []
  Earlier live items ∧
    (∃ loop ready placed, ZeroKeyAtCommitment hash signature
      (Core.SequencePool.headers 4) (Core.SequencePool.payload 2) ended loop ∧
      ZeroKeyLiteralPlaced hash (Core.SequencePool.headers 4) items loop ready placed checked) ∧
    ZeroKeyOriginal flags signature s checked.mem ∧
    ItemStack permissions reserved checked.mem sp (Core.SequencePool.headers 4) 4
      (items ++ [(Core.SequencePool.payload 3, hash)])

/-- The actual linked push publishes the 20-byte commitment
above the computed digest, preserving the original caller. -/
theorem ZeroKeyPublished.literal (h : ZeroKeyPublished flags hash signature s call result ended)
    (source : Source hash ended.mem) (caller : CallerFrame flags s ended.mem)
    (size : hash.length = 20) :
    ∃ checked, ZeroKeyLiteralPath flags hash signature s ended checked := by
  have earlier : Earlier live (hashItems (signatureSlot signature) 0 (Core.SequencePool.payload 2)
      signature []) :=
    h.earlier.append (by simp) ((Hash160.hash160_length []).le.trans (by decide))
  obtain ⟨loop, entry⟩ := h.advance source size
  obtain ⟨ready, read, keep⟩ := readZeroKeyCommitment entry earlier size
  obtain ⟨placed, checked, step, frame⟩ := pushZeroKeyLiteral read earlier rfl size
  have original : ZeroKeyOriginal flags signature s ended.mem :=
    ⟨h.inputs, h.flagsWord, h.saved, caller⟩
  have allItems := earlier.append (by simp [hashItems]) (size.le.trans (by decide : 20 ≤ 520))
  exact ⟨checked, earlier, ⟨loop, ready, placed, entry, step⟩,
    original.after (keep.trans frame), zeroKeyMainFour allItems rfl step.stack⟩

/-- The checked placement supplies the usual four-item continuation
for the same digest return and original locking invocation. -/
theorem ZeroKeyLiteralPath.pushed (path : ZeroKeyLiteralPath flags hash signature s ended checked)
    (h : ZeroKeyPublished flags hash signature s call result ended) :
    ZeroKeyCommitment hash signature (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result checked := by
  obtain ⟨earlier, ⟨loop, ready, placed, entry, step⟩, _⟩ := path
  exact ⟨rfl, earlier, ended, loop, ready, placed, h.toZeroKeyHashComplete, entry, step⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
