import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashStub
import BtcLean.Impl.ISA.X86.VerifyUnlockHashMove

/-!
  # The exact 20-byte digest transfer with the P2SH backup protected

  The service used by OP_HASH160 writes only the requested bytes.
  Following the checked PLT jump with unchanged memory identifies
  the precise source state of that response.

  Checked claims:
  * The 20-byte copy into payload slot two preserves the backup interval.
  * The existing transfer contract still records the exact digest and ABI.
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

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader)
open StackItems

variable {hash signature : List UInt8} {address array fresh : Word}
  {call result returned request alloc stub copied : State}

private theorem copyKeeps (pc : s.pc = move)
    (dst : s.regs 7 = Core.SequencePool.payload 2) (len : s.regs 2 = 20)
    (reply : respond s = some t) : Tokenizer.Keeps reserved s.mem t.mem := by
  have step : respond s = some (SequencePool.copy s) := by
    simp only [respond, pc]
    rfl
  rw [step, Option.some.injEq] at reply
  subst t
  intro x hx
  apply ite_eq_right
  rw [dst, len]
  intro hit
  have whereAt := Core.SequencePool.region (pointer := Core.SequencePool.payload 2)
    (n := 20) (by decide) hit
  rcases hx with old | saved
  · exact (not_le_of_gt (lt_of_lt_of_le (lower _ old) (by decide))) whereAt.1
  have lo := (Core.SequencePool.region (pointer := vector) (n := 4096) (by decide) saved).1
  exact (not_le_of_gt (lt_of_lt_of_le whereAt.2 (by decide))) lo

/-- The actual import and resolved transfer put the computed
digest into the new payload while preserving the saved stack. -/
theorem moveZeroKeyDigest (h : AtTransfer array fresh alloc stub)
    (base : ZeroKeyRemoved hash signature array fresh call result returned)
    (recall : Recycled signature [] (signatureSlot signature) 0 array fresh returned request alloc)
        :
    ∃ copied, Transferred signature [] (signatureSlot signature) 0 array fresh stub copied ∧
      Tokenizer.Keeps reserved stub.mem copied.mem := by
  let keep := survivors signature [] (signatureSlot signature) 0 array
  have source : Span keep (reader 20) 20 :=
    (regionSpan live (by decide : (reader 20).toNat + 20 ≤ 2 ^ 64)).mono
      fun _ hx => .inl (.inl hx)
  obtain ⟨top, align, _, read, ret, valid, _⟩ := h.entry
  obtain ⟨dst, src, len⟩ := h.args
  obtain ⟨bp, _, slot, temp, size, tls⟩ := h.saved
  have loaded := recall.supply.path h.path
  obtain ⟨image, exec, slotRead, target, canonical⟩ := loaded.2
  let entry : State := ⟨move, stub.regs, stub.flags, stub.mem, stub.fsBase⟩
  have jump : CheckedTrace permissions stub entry := by
    have same : (⟨0 + coreAMD64MemmovePLTBase, stub.regs, stub.flags, stub.mem, stub.fsBase⟩ :
        State) = stub := by rw [← h.pc]
    rw [← same]
    exact Memmove.arrives image exec slotRead target canonical
  have req : Memmove.Request permissions keep move 20 entry := by
    dsimp only [entry]
    exact ⟨rfl, canonical, align, read, by rw [top]; exact survivorSpan (held (by decide)),
      by rw [ret]; exact valid, by decide, by decide, len,
      by rw [src]; exact readable (by decide), by rw [src]; exact source,
      by rw [dst]; exact recall.space.2.1, by rw [dst]; exact recall.space.1.2.2⟩
  obtain ⟨s, reply, moved⟩ := library keep 20 entry req
  have via : Memmove.Via permissions keep respond move (coreAMD64EvalScriptBase + 3032)
      (sp - 8) (reader 20) fresh 20 stub s :=
    ⟨entry, jump, req, top, by rw [← top]; exact ret, dst, src, reply, moved⟩
  have fixed : Tokenizer.Keeps reserved stub.mem s.mem :=
    copyKeeps (s := entry) req.1 (dst.trans base.release.dup) len reply
  have moved : Memmove.Moved keep 20 stub s := moved
  refine ⟨s, ?_, fixed⟩
  obtain ⟨abi, val, bytes⟩ := moved
  obtain ⟨_, _, _, _, exit, _⟩ := base.control
  refine ⟨via, abi, abi.1.trans ret, ⟨val.trans dst, afterMove via⟩,
    ⟨by rw [abi.2.1, top]; rfl, (abi.2.2.2.1 5 (by decide)).trans bp,
      (abi.2.2.2.1 3 (by decide)).trans slot, (abi.2.2.2.1 13 (by decide)).trans temp,
      (abi.2.2.2.1 14 (by decide)).trans size, abi.2.2.1.trans tls⟩, ?_, ?_,
    abi.2.2.2.2.mapped (survivorSpan (held (by decide +kernel)))
      (Eval.preserve h.path recall.image exit.exec), loaded.moved via⟩
  · have arr : Span keep array 96 := regionSpan _ (by rw [base.release.slots]; decide)
    have sep : DisjointRead (sp - 8) 8 (array + 48#64) 24 :=
      (base.stack.apart (held (by decide))).field 48 24 (by decide)
    refine (Eval.Payload.spareInitial alloc.mem (array + 48#64) fresh 20).after ?_
    intro i hi
    rw [abi.2.2.2.2.read ((arr.field 48 24 (by decide)).field i 8 hi), h.mem]
    exact (sep.field i 8 hi).read_store ..
  have digest := h.frame.digest base.release.slots
    (recall.frame.digest base.release.slots base.digest)
  intro i hi
  rw [dst, src] at bytes
  exact (bytes i (hi.trans_le (Hash160.hash160_length []).le)).trans (digest.2 i hi)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
