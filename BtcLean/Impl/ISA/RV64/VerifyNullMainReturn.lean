import BtcLean.Impl.ISA.Core.StackItemsBackedFrame
import BtcLean.Impl.ISA.RV64.EvalInitialSlots
import BtcLean.Impl.ISA.RV64.VerifyNullItem
import BtcLean.Impl.ISA.RV64.VerifyNullMainFirst
import BtcLean.Impl.ISA.RV64.VerifyStackNullLoop
import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagMemory

/-!
  # The RV64 return after a null signature

  On a commitment mismatch the key still occupies the second slot,
  between the empty signature and a false Boolean. Once CHECKSIG has
  consumed the key, only the false Boolean remains. In either case
  the allocation still contains space for four headers.

  Checked claims:
  * A mismatch releases the second slot's payload and the 96-byte array.
  * A completed false CHECKSIG releases only the array.
  * Both paths restore the caller and return zero with the status memory intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions respond)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s : State} {key : List UInt8} {flags : Flags}

open Core.SequencePool (headers payload)
open Core.StackItems (withRegion regionSpan restrictFresh)
open VerifySequenceFixture (live releases)

/-- With the key between two null items, the destructor selects the
key in slot one, releases it and the full array, and returns false. -/
theorem finishNullMismatch
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem)
    (entry : MainEntry coreRV64VerifyScriptBase s)
    (leave : Leaving (registers flags) sp 0x6028 0 s.regs)
    (stack : Output.Header s.mem (sp + 56) (headers 4) (headers 4 + 72) (headers 4 + 96))
    (trailing : readLE s.mem (headers 4 + 48) 8 = 0)
    (original : Eval.Payload.Initial.Entries permissions live s.mem (headers 4) 4
      [(0, []), (payload 1, key)]) :
    ∃ back, StackDeleted permissions live respond coreRV64VerifyScriptBase sp (headers 4) 4
        [(payload 1, key)] s back ∧
      Returns permissions back (fun t => t.pc = registers flags 1 ∧
        GetOp.Restored (registers flags) t.regs ∧ t.regs 10 = 0 ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain ⟨data, owned, slots⟩ := original
  have first : DataAccess permissions.readable (headers 4) 8 :=
    ⟨by decide, by simpa using slots.1.2.1.field 0 8 (by decide)⟩
  have pos : 0 < key.length := by
    cases key with
    | nil => exact ((show payload 1 ≠ 0 by decide) (owned.null _ (by simp))).elim
    | cons => simp
  have held := regionSpan live slots.2.2.2.1.le
  have pending : Pending permissions (withRegion live (headers 4) 96) s.mem
      (headers 4 + 24) [(payload 1, key)] :=
    ⟨⟨pos, (owned.extended slots).tail.head pos, .nil⟩, data.tail, by decide,
      by change (headers 4 + 24).toNat + 24 < 2 ^ 64; decide,
      slots.1.2.1.field 24 24 (by decide), held.field 24 24 (by decide)⟩
  have tail : NullTail permissions (withRegion live (headers 4) 96) s.mem (headers 4 + 48) :=
    ⟨⟨by decide, slots.1.2.1.field 48 8 (by decide)⟩, held.field 48 8 (by decide),
      trailing, by decide⟩
  have cap := stack.2.2
  rw [BitVec.add_assoc] at cap
  have select := pending.afterInitialNull (capacity := 4) (endPtr := headers 4 + 72)
    env entry leave stack (by decide) (by decide) first data.head.1.1
  exact pending.finishNull (slot := headers 4 + 24) (capacity := 4) tail env
    ⟨stack.1, cap⟩ (restrictFresh slots (fun _ h => .inl h)) select
    (releases _ _ _ _)

/-- The lone false item has no payload. Core releases the original
four-slot array, restores the caller and returns zero. -/
theorem finishNullFalse
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem)
    (entry : MainEntry coreRV64VerifyScriptBase s)
    (leave : Leaving (registers flags) sp 0x6028 0 s.regs)
    (stack : Output.Header s.mem (sp + 56) (headers 4) (headers 4 + 24) (headers 4 + 96))
    (zero : readLE s.mem (headers 4) 8 = 0)
    (slots : Heap.Fresh live permissions.readable permissions.writable 0 0 (headers 4) 96) :
    ∃ back, StackDeleted permissions live respond coreRV64VerifyScriptBase sp (headers 4) 4
        [] s back ∧
      Returns permissions back (fun t => t.pc = registers flags 1 ∧
        GetOp.Restored (registers flags) t.regs ∧ t.regs 10 = 0 ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  have first : DataAccess permissions.readable (headers 4) 8 :=
    ⟨by decide, by simpa using slots.1.2.1.field 0 8 (by decide)⟩
  exact finishNullItemFrom (capacity := 4) env entry leave stack first zero slots
    (releases _ _ _ _)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
