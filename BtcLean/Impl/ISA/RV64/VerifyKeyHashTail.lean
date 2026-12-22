import BtcLean.Impl.ISA.RV64.VerifyKeyHashDigest
import BtcLean.Impl.ISA.RV64.EvalHashFill

/-!
  # The RV64 Core digest fill through memset

  The first byte store precedes the resolved library call. Its
  target and link come from the loaded code and jump slot.

  Checked claims:
  * The call requests exactly the writable 19-byte tail.
  * The service returns at the saved link with the top key slot
    and the interpreter image intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live readable writable)
open Core.SequencePool (reader)
open Eval.Hash (prepare)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {t call out back : State}

/-- The callee receives the address following the first zero.
The service clears the tail and returns to the selected link. -/
def Tail (out back : State) : Prop :=
  ∃ stub entry,
    CheckedTrace permissions out stub ∧ stub.pc = coreRV64MemsetPLTBase ∧
    CheckedTrace permissions stub entry ∧ entry.pc = fill ∧
    entry.regs 1 = coreRV64EvalScriptBase + 1746 ∧ entry.regs 10 = reader 20 + 1 ∧
    entry.regs 11 = 0 ∧ entry.regs 12 = 19 ∧
    Span permissions.writable (entry.regs 10) 19 ∧ (entry.regs 2).toNat % 16 = 0 ∧
    respond entry = some back ∧ back.pc = coreRV64EvalScriptBase + 1746 ∧
    back.regs = entry.regs ∧ back.regs 2 = child sp ∧ back.regs 8 = reader 20 + 20 ∧
    back.regs 20 = out.regs 20 ∧ Eval.Dup.LoopRegs out.regs back.regs ∧
    back.mem = storeLE 19 (prepare out.mem (child sp) (reader 20)) (reader 20 + 1) 0 ∧
    Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript back.mem

variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The buffer returned by operator new receives a byte store
and a 19-byte zero fill through the linked import stub. -/
theorem BufferAt.tail (acquired : BufferAt sig hash signature key ptr address array fresh
    t call out start) : ∃ back, Tail out back := by
  obtain ⟨_, _, _, _, _, _, _, _, _, pc, top, dest, _, len, count, _, space,
    _, _, _, _, lib, image, exec⟩ := acquired
  obtain ⟨stub, path, plt, link, start, zero, size, endPtr, slot, loop, mem⟩ :=
    Eval.Hash.tailCall (r := out.regs) image exec
      (by rw [top]; exact writable (by decide) (by decide)) (by rw [top]; decide)
      dest len count space.2.1
  rw [← pc] at path
  rw [top] at mem
  have bound := afterTrace lib path
  obtain ⟨entry, route, target, _, _, same, held⟩ :=
    Memset.arrives (r := stub.regs) bound.text bound.read bound.resolved bound.even bound.exec
  change stub.pc = 0 + coreRV64MemsetPLTBase at plt
  rw [← plt] at route
  have ra := (held 1 (by decide) (by decide)).trans link
  have dst := (held 10 (by decide) (by decide)).trans start
  have value := (held 11 (by decide) (by decide)).trans zero
  have length := (held 12 (by decide) (by decide)).trans size
  have span : Span permissions.writable (entry.regs 10) 19 := by
    rw [dst]
    exact space.2.1.field 1 19 (by decide)
  have saved : Eval.Dup.LoopRegs out.regs entry.regs := by
    intro j hj
    have js := hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at js
    exact (held j (by omega) (by omega)).trans (loop j hj)
  have stack := (saved 2 (by decide)).trans top
  refine ⟨⟨entry.regs 1, entry.regs, storeLE 19 entry.mem (entry.regs 10) 0⟩,
    stub, entry, path, plt, route, target, ra, dst, value, length, span,
    by rw [stack]; decide, VerifySequencePool.fillTail target value length, ra, rfl,
    stack, (held 8 (by decide) (by decide)).trans endPtr,
    (held 20 (by decide) (by decide)).trans slot, saved, ?_, ?_⟩
  · dsimp only
    rw [same, mem, dst]
  have mapped := route.mapped (path.mapped image exec.2) exec.2
  intro i hi
  exact (span.store_outside (permissions.protectedCode _ (exec.2.2 i hi)) _ _).trans (mapped i hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
