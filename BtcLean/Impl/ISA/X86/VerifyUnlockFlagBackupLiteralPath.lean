import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLiteralPush
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupCallerFrame

/-!
  # The active four-slot stack and the original saved pair

  The checked commitment path begins in the very state reached
  by the hash publication. The reader's separate copy and the new
  fourth payload are disjoint from the original saved region.

  Checked claims:
  * Both caller choices reach the comparison operands with the original flags.
  * All four active item allocations are separate from the saved pair.
  * The ordinary direct-push contract holds for this particular path.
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

variable {flags : Script.Flags} {hash signature key : List UInt8} {address : Word}
  {call result ended checked : State} {m out : Memory} {items : Items}

/-- The signature-check slots, their actual flag word and the
conditional saved stack retained from the same locking call. -/
structure Original (flags : Script.Flags) (signature key : List UInt8)
    (s : State) (m : Memory) : Prop where
  /-- The original invocation supplies the four input slots. -/
  inputs : Eval.InputSlots m sp data (s.regs 1) s.regs
  /-- The flag spill holds all consensus bits. -/
  flagsWord : (readLE m (sp + 104#64) 4).truncate 32 = Spend.coreFlagWord flags
  /-- The P2SH selector and conditional backup still match the unlocking pair. -/
  saved : SavedCopy flags signature key m
  /-- Both return frames retain their exact callers, arguments and guard words. -/
  caller : CallerFrame flags s m

/-- A transition preserving the literal's protected reads retains
the original signature-check inputs and conditional saved stack. -/
theorem Original.after (h : Original flags signature key s m) (keep : LiteralKeeps m out) :
    Original flags signature key s out := by
  have slots := keep.inputs h.inputs
  exact ⟨slots, slots.2.2.2.trans (h.inputs.2.2.2.symm.trans h.flagsWord), keep.saved h.saved,
    keep.caller h.caller⟩

/-- The four active slots are outside the reserved interval,
as are all their currently owned payloads. -/
theorem mainFour (earlier : Earlier live items) (depth : items.length = 4)
    (stack : MainStack permissions live m sp (Core.SequencePool.headers 4) 4 items) :
    MainStack permissions reserved m sp (Core.SequencePool.headers 4) 4 items := by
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
def LiteralPath (flags : Script.Flags) (hash signature key : List UInt8) (ptr address : Word)
    (s ended checked : State) : Prop :=
  let items := hashItems ptr address (Core.SequencePool.payload 2) signature key
  Earlier live items ∧
    (∃ loop ready placed, AtCommitment hash signature key ptr address
      (Core.SequencePool.headers 4) (Core.SequencePool.payload 2) ended loop ∧
      LiteralPlaced hash (Core.SequencePool.headers 4) items loop ready placed checked) ∧
    Original flags signature key s checked.mem ∧
    MainStack permissions reserved checked.mem sp (Core.SequencePool.headers 4) 4
      (items ++ [(Core.SequencePool.payload 3, hash)])

/-- The actual linked push publishes the 20-byte commitment
above the computed digest, preserving the original caller. -/
theorem Published.literal (h : Published flags hash signature key ptr address s call result ended)
    (source : Source hash ended.mem) (caller : CallerFrame flags s ended.mem)
    (size : hash.length = 20) :
    ∃ checked, LiteralPath flags hash signature key ptr address s ended checked := by
  have earlier : Earlier live (hashItems ptr address (Core.SequencePool.payload 2) signature key) :=
    h.earlier.append (by simp) ((Hash160.hash160_length key).le.trans (by decide))
  obtain ⟨loop, entry⟩ := h.advance source size
  obtain ⟨ready, read, keep⟩ := readCommitment entry earlier size
  obtain ⟨placed, checked, step, frame⟩ := pushLiteral read earlier rfl size
  have original : Original flags signature key s ended.mem :=
    ⟨h.inputs, h.flagsWord, h.saved, caller⟩
  have allItems := earlier.append (by simp [hashItems]) (size.le.trans (by decide : 20 ≤ 520))
  exact ⟨checked, earlier, ⟨loop, ready, placed, entry, step⟩,
    original.after (keep.trans frame), mainFour allItems rfl step.stack⟩

/-- The checked placement supplies the usual four-item continuation
for the same digest return and original locking invocation. -/
theorem LiteralPath.pushed (path : LiteralPath flags hash signature key ptr address s ended checked)
    (h : Published flags hash signature key ptr address s call result ended) :
    PushedCommitment hash signature key ptr address (Core.SequencePool.headers 4)
      (Core.SequencePool.payload 2) call result checked := by
  obtain ⟨earlier, ⟨loop, ready, placed, entry, step⟩, _⟩ := path
  exact ⟨rfl, earlier, ended, loop, ready, placed, h.toHashComplete, entry, step⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
