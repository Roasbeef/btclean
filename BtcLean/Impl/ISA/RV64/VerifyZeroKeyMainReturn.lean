import BtcLean.Impl.ISA.Core.StackItemsBackedFrame
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyCleanup
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyDigestInputs
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyMainTail

/-!
  # Returning from the RV64 verifier with a null key and false comparison

  Checked claims:
  * The main stack owns exactly the signature payload when it is nonempty.
  * Core visits three headers and frees its four-header allocation.
  * Both paths return false to the original caller with live memory intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)
open Core.SequencePool (headers payload)
open Core.StackItems (withRegion regionSpan restrictFresh)

set_option maxRecDepth 65536

variable {s : State} {xs : List UInt8} {flags : Flags}

/-- The signature is the sole possible active payload after a mismatch. -/
def zeroKeyBuffers (xs : List UInt8) : StackItems.Items :=
  if xs = [] then [] else [(payload 0, xs)]

/-- The verifier releases a nonempty signature, skips both trailing
null items and returns false after deleting the header allocation. -/
theorem finishZeroKeyMismatch
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem)
    (entry : MainEntry coreRV64VerifyScriptBase s)
    (leave : Leaving (registers flags) sp 0x6028 0 s.regs)
    (stack : Output.Header s.mem (sp + 56) (headers 4) (headers 4 + 72) (headers 4 + 96))
    (trailing : readLE s.mem (headers 4 + 48) 8 = 0)
    (original : Eval.Payload.Initial.Entries permissions live s.mem (headers 4) 4
      [(firstPtr xs, xs), (0, [])]) :
    ∃ back, StackDeleted permissions live zeroKeyReply coreRV64VerifyScriptBase sp (headers 4) 4
        (zeroKeyBuffers xs) s back ∧
      Returns permissions back (fun t => t.pc = registers flags 1 ∧
        GetOp.Restored (registers flags) t.regs ∧ t.regs 10 = 0 ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain ⟨data, owned, slots⟩ := original
  have first : DataAccess permissions.readable (headers 4) 8 :=
    ⟨by decide, by simpa using slots.1.2.1.field 0 8 (by decide)⟩
  have held := regionSpan live slots.2.2.2.1.le
  have key : NullTail permissions (withRegion live (headers 4) 96) s.mem (headers 4 + 24) :=
    ⟨⟨by decide, slots.1.2.1.field 24 8 (by decide)⟩, held.field 24 8 (by decide),
      data.tail.head.1.1, by decide⟩
  have tail : NullTail permissions (withRegion live (headers 4) 96) s.mem (headers 4 + 48) :=
    ⟨⟨by decide, slots.1.2.1.field 48 8 (by decide)⟩, held.field 48 8 (by decide),
      trailing, by decide⟩
  have cap := stack.2.2
  rw [BitVec.add_assoc] at cap
  have bounds : ArrayBounds s.mem sp (headers 4) 4 := ⟨stack.1, cap⟩
  have fresh := restrictFresh slots (more := live) (fun _ h => .inl h)
  unfold zeroKeyBuffers
  split
  · rename_i empty
    subst xs
    exact key.finishTwo (capacity := 4) tail env bounds fresh
      (firstOfThreeNull (capacity := 4) env entry leave stack first data.head.1.1)
      (zeroKeyReleases _ _ _ _)
  rename_i nonempty
  have pos := List.length_pos_of_ne_nil nonempty
  rw [firstPtr, signaturePtr, ite_eq_right nonempty] at data owned slots
  have one := (owned.extended slots).prefix (items := [(payload 0, xs)]) (rest := [(0, [])])
  have pending : Pending permissions (withRegion live (headers 4) 96) s.mem
      (headers 4) [(payload 0, xs)] :=
    ⟨⟨pos, one.head pos, .nil⟩,
      data.prefix (items := [(payload 0, xs)]) (rest := [(0, [])]), by decide,
      by change (headers 4).toNat + 24 < 2 ^ 64; decide,
      by simpa using slots.1.2.1.field 0 24 (by decide),
      by simpa using held.field 0 24 (by decide)⟩
  have path := pending.firstFrom (capacity := 4) env entry leave stack (by decide)
  have runtime := zeroKeyReleases (headers 4) 4 [(payload 0, xs)] s
  rw [StackReleases] at runtime
  obtain ⟨t, drop, pc, frame, cur, stop, keep⟩ :=
    releaseSelected env path pending.access.2.1 pending.entries.head.1.2.2 (by decide)
      (runtime.1 pending.owned.head.2.1.2.2)
  have kept : Tokenizer.Keeps live s.mem t.mem := fun a ha => keep a (.inl (.inl ha))
  have arr : Tokenizer.Keeps (withRegion live (headers 4) 96) s.mem t.mem :=
    fun a ha => keep a (.inl ha)
  obtain ⟨back, deleted, before, out, trace, ret, step, link, restore, result, same⟩ :=
    (key.after arr).finishTwo (capacity := 4) (tail.after arr) (env.after kept)
      (bounds.after env.frame.2 kept) fresh ⟨t, .refl, pc, rfl, frame, cur, stop⟩
      (runtime.2 t drop pc)
  exact ⟨back, by rw [StackDeleted]; exact ⟨t, drop, deleted⟩,
    before, out, trace, ret, step, link, restore, result,
    fun a ha => (same a ha).trans (kept a ha)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
