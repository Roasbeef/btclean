import BtcLean.Impl.ISA.RV64.VerifyZeroKeyReplayRead

/-!
  # Replaying the unlocking return with a single RV64 allocator

  Checked claims:
  * Both empty and nonempty signatures use the new allocator throughout.
  * Entry fills, the returned interpreter and the verifier share their reached states.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (sp fill)
open VerifySequenceFixture (live regs)
open Verify
open Eval.Payload
open Eval.Payload.Sequence (Reached protect retain)
open Eval.Payload.Initial (WithZeroKey)
open SequencePool (headers payload reader)

set_option maxRecDepth 65536

variable {s t : State} {xs sig pk : List UInt8} {signature : Script.Token} {flags : Script.Flags}

/-- The exact dispatch and growth call for the empty second token. -/
def EmptyPushReplay (keep : Word → Prop) (s t : State) : Prop :=
  let base := coreRV64EvalScriptBase
  ∃ regs back, CheckedTrace permissions s ⟨base + -0x4b752, regs, s.mem⟩ ∧
    Full.Called base s.regs regs (headers 1) 1 ∧
    StackCopy.NullGrowth permissions keep zeroKeyReply (base + -0x4b752) (s.regs 2 + -112)
      (headers 1) (headers 2) 1 ⟨base + -0x4b752, regs, s.mem⟩ back ∧
    CheckedTrace permissions back t

private theorem second {keep : Word → Prop}
    (h : Full.ViaNull keep (headers 1) (headers 2) 1 s t) :
    EmptyPushReplay keep s t := by
  obtain ⟨rs, back, before, args, calls, tail⟩ := h
  exact ⟨rs, back, before, args, replayNullGrowth calls, tail⟩

/-- A single allocator witnesses the read, copy and optional reader
release for both unlocking paths. -/
def UnlockReplay (xs : List UInt8) (s back : State) : Prop :=
  let base := coreRV64EvalScriptBase
  let top := child sp
  if xs = [] then
    ∃ first read,
      Eval.Copy.ViaCopy permissions live zeroKeyReply base top (headers 1) s first ∧
      first.pc = base + 372 ∧ CheckedTrace permissions first read ∧
      read.pc = base + 400 ∧ EmptyPushReplay live read back ∧ back.pc = base + 508
  else
    let cap := xs.length
    let buf := reader cap
    let items := [(payload 0, xs)]
    ∃ first read pushed,
      Reached permissions live zeroKeyReply base 0x5300 top s
        items (headers 1) 1 buf cap first ∧ first.pc = base + 372 ∧
      Sequence.Read permissions (protect live items (headers 1) 1) zeroKeyReply
        base top buf cap buf 0 first read ∧ read.pc = base + 400 ∧
      EmptyPushReplay (retain live items buf cap) read pushed ∧ pushed.pc = base + 11122 ∧
      ViaDelete permissions (Sequence.retained live top (items ++ [(0, [])]) (headers 2) 2)
        zeroKeyReply base top buf cap pushed back

/-- The same entry and returned interpreter state form a checked
path when every service is answered by the new allocator. -/
theorem replayUnlock (path : WithZeroKey live (child sp) xs s t) : UnlockReplay xs s t := by
  unfold WithZeroKey at path
  simp only [UnlockReplay]
  by_cases empty : xs = []
  · rw [ite_eq_left empty] at path ⊢
    obtain ⟨first, read, alloc, pc, trace, site, push, last⟩ := path
    exact ⟨first, read, replayNew alloc (by decide) (fun _ _ h => reply_kept h), pc,
      trace, site, second push, last⟩
  rw [ite_eq_right empty] at path ⊢
  obtain ⟨first, read, pushed, reached, pc, run, here, push, done, release⟩ := path
  exact ⟨first, read, pushed, replayFirst reached rfl, pc, replayRead run, here, second push,
    done, replayDelete release⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Starting at verifier entry the two fills, interpreter and
return instruction reach precisely the same state. -/
theorem ZeroKeyUnlocked.replay (h : ZeroKeyUnlocked flags sig pk signature t) :
    ∃ entry back before, Memset.Via permissions fill zeroKeyReply [sp + 217, sp + 258]
      ⟨coreRV64VerifyScriptBase, registers flags, memory sig pk⟩ entry ∧
    EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 224 (regs 10) 216 entry ∧
    UnlockReplay signature.data entry back ∧
    CheckedTrace permissions back before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
    CheckedStep permissions before t := by
  obtain ⟨entry, back, before, fills, call, path, rest⟩ := h.path
  exact ⟨entry, back, before, replayFills fills, call, replayUnlock path, rest⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
