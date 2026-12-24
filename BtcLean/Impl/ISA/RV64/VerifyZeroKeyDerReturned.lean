import BtcLean.Impl.ISA.RV64.VerifyZeroKeyDerExit
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyMainReturn
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyUnwind

/-!
  # The public SIG_DER return with an empty RV64 key

  VerifyScript frees the optional saved copy, the signature on the active
  stack and the four-slot header array. The null key needs no release.

  Checked claims:
  * A two-item stack with a null key is destroyed with one payload release.
  * The original caller receives zero and error 23.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept)
open Verify
open BtcLean.Script (Flags)
open Core.SequencePool (headers payload reader)
open Core.StackItems (withRegion regionSpan restrictFresh)

set_option maxRecDepth 65536

variable {s failed out : State} {hash xs : List UInt8} {flags : Flags}

/-- The verifier frees the nonempty signature, skips the null key and frees
the header array before its return of false. -/
theorem finishZeroKeyPair (signed : xs ≠ [])
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem)
    (entry : MainEntry coreRV64VerifyScriptBase s)
    (leave : Leaving (registers flags) sp 0x6028 0 s.regs)
    (stack : Output.Header s.mem (sp + 56) (headers 4) (headers 4 + 48) (headers 4 + 96))
    (original : Eval.Payload.Initial.Entries permissions live s.mem (headers 4) 4
      [(firstPtr xs, xs), (0, [])]) :
    ∃ back, StackDeleted permissions live zeroKeyReply coreRV64VerifyScriptBase sp (headers 4) 4
        [(payload 0, xs)] s back ∧
      Returns permissions back (fun t => t.pc = registers flags 1 ∧
        GetOp.Restored (registers flags) t.regs ∧ t.regs 10 = 0 ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain ⟨data, owned, slots⟩ := original
  have held := regionSpan live slots.2.2.2.1.le
  have key : NullTail permissions (withRegion live (headers 4) 96) s.mem (headers 4 + 24) :=
    ⟨⟨by decide, slots.1.2.1.field 24 8 (by decide)⟩, held.field 24 8 (by decide),
      data.tail.head.1.1, by decide⟩
  have cap := stack.2.2
  rw [BitVec.add_assoc] at cap
  have bounds : ArrayBounds s.mem sp (headers 4) 4 := ⟨stack.1, cap⟩
  have fresh := restrictFresh slots (more := live) (fun _ h => .inl h)
  have pos := List.length_pos_of_ne_nil signed
  rw [firstPtr, signaturePtr, ite_eq_right signed] at data owned slots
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
  have same : Tokenizer.Keeps live s.mem t.mem := fun a ha => keep a (.inl (.inl ha))
  have arr : Tokenizer.Keeps (withRegion live (headers 4) 96) s.mem t.mem :=
    fun a ha => keep a (.inl ha)
  obtain ⟨back, deleted, before, out, trace, ret, step, link, restore, result, last⟩ :=
    (key.after arr).finish (capacity := 4) (env.after same)
      (bounds.after env.frame.2 same) fresh pc frame cur (stop.trans (by decide))
      (runtime.2 t drop pc)
  exact ⟨back, by rw [StackDeleted]; exact ⟨t, drop, deleted⟩,
    before, out, trace, ret, step, link, restore, result,
    fun a ha => (last a ha).trans (same a ha)⟩

/-- The saved copy, the signature and the header array are released before
the checked return of zero with error 23. -/
def ZeroKeyDerReturned (flags : Flags) (xs : List UInt8) (out result : State) : Prop :=
  ∃ start back, ZeroKeyUnwind flags xs out start ∧
    StackDeleted permissions live zeroKeyReply coreRV64VerifyScriptBase sp (headers 4) 4
      [(payload 0, xs)] start back ∧
    Returns permissions back (· = result) ∧
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 23 ∧
    Tokenizer.Keeps live out.mem result.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The interpreter's SIG_DER return reaches the original caller for either
P2SH setting. -/
theorem ZeroKeyDerExit.finish (failure : ZeroKeyDerExit flags hash xs s failed out)
    (signed : xs ≠ []) (size : hash.length = 20) :
    ∃ result, ZeroKeyDerReturned flags xs out result := by
  obtain ⟨_, pc, no, caller, restored, image, status, stack⟩ := failure
  obtain ⟨env, start, path, entry, leave, mem⟩ := caller.unwind pc no restored image size
  rw [← mem] at env stack
  obtain ⟨back, drop, before, result, trace, ret, step, link, restore, zero, same⟩ :=
    finishZeroKeyPair signed env entry leave stack.header stack.contents
  rw [mem] at same
  refine ⟨result, start, back, path, drop, ⟨before, result, trace, ret, step, rfl⟩,
    link, restore, zero, ?_, same⟩
  rw [same.read (show Span live 0x4000 4 from kept (by decide))]
  exact status

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
