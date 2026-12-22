import RattleReleaseChain

/-!
  # The concrete array delete feeding the Core return

  The original stack loop knows the selected answer and frame
  pointer at the last call. Retain them across the measured
  service reply so they can be checked by the processor.

  Checked claims:
  * The checked last iteration resumes with both values and the caller.
  * A null slot adds no request and leaves the memory unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open VerifyWitness (sp resume resume_abi)
open Core.StackItems (Items)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok : Bool} {array slot : Word} {s t : State}

/-- The main stack releases its payloads and four slots in order. Its
last service response has the exact state needed by the guarded return. -/
def LastStack (flags : Script.Flags) (ok : Bool) (array : Word)
    (items : Items) (s : State) : Prop :=
  ∃ back, Released ok array items s back ∧ RetireReady flags ok back ∧
    Verify.Retained live sp s.mem back.mem

/-- The last loop iteration requests a 96-byte array delete. Its
concrete ABI response preserves the guarded frame and the Boolean. -/
theorem last_array
    (env : Cleanup permissions live coreAMD64VerifyScriptBase sp s.fsBase
      0xc0ffee 0x5000 (flagRegisters flags) s.mem)
    (thread : s.fsBase = 0x6000)
    (pc : s.pc = coreAMD64VerifyScriptBase + 798)
    (leave : Leaving sp array (slot + 24) ok s.regs)
    (cur : s.regs 14 = slot)
    (limit : readLE s.mem (sp + 2000#64) 8 = array + 96#64)
    (slots : DataAllocation live permissions array 96) :
    LastStack flags ok array [] s := by
  obtain ⟨t, path, cycles, memory, args, bp, result⟩ :=
    release_call (f := s.flags) (fs := s.fsBase) env.code.1 env.access env.write
      (by decide) leave (by rw [cur]) slots.1.1 limit env.target env.code.2.1
  have entry : (⟨coreAMD64VerifyScriptBase + 798, s.regs, s.flags, s.mem, s.fsBase⟩ :
      State) = s := by rw [← pc]
  rw [entry] at path
  have ask := env.request path args slots.1.1
  have abi := resume_abi live t 0
  obtain ⟨after, intact⟩ := env.after ask abi.2.2.2.2
  obtain ⟨next, stack, fs⟩ := ask.resume abi
  rw [thread] at after
  have keep := abi.2.2.2.1
  refine ⟨resume t 0, ?_, ⟨next, fs.trans thread, rfl, stack,
    (keep 5 (by decide)).trans bp, (keep 12 (by decide)).trans result, after⟩, intact⟩
  rw [Released]
  exact ⟨s, t, .refl, rfl, pc, thread, env.code.1, limit, leave.2.2.1, slots, ask,
    by rw [pc]; exact cycles, memory, result, deleteAt args.1, abi⟩

/-- Skipping a null item preserves the delete request, the reply
and the byte memory entering the epilogue. -/
theorem LastStack.beforeEmpty (h : LastStack flags ok array [] t)
    (step : CheckedTrace permissions s t) (mem : t.mem = s.mem) :
    LastStack flags ok array [] s := by
  obtain ⟨back, deleted, frame, keep⟩ := h
  rw [Released] at deleted
  obtain ⟨pre, call, path, same, issued⟩ := deleted
  refine ⟨back, ?_, frame, mem ▸ keep⟩
  rw [Released]
  exact ⟨pre, call, step.trans path, same.trans mem, issued⟩

#assert_axioms LastStack
#assert_axioms last_array
#assert_axioms LastStack.beforeEmpty

end BtcLean.Impl.ISA.X86.Rattle
