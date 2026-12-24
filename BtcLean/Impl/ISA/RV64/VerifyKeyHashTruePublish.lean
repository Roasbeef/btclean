import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueStack
import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueAllocate

/-!
  # Publishing the RV64 true item after allocation

  The byte copy starts from the allocator's resumed machine.
  The interpreter reuses its saved opcode after the write to select
  the CHECKSIG continuation.

  Checked claims:
  * The checked copy fills the first vector and preserves the depth registers.
  * The linked publication consumes the original opcode and updates the stack end.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {script signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (headers payload reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open VerifyWitness (sp)
open Verify (child)
open Eval.Dup (LoopRegs)

variable {a b c d out x y z : State}

variable [supplied : Core.CallerMemory (BitVec 64)]
variable {keep : Word → Prop}

variable [room : StackRoom (BitVec 64)]

/-- From the allocator return, the pointer stores and byte copy fill
one slot at the base of the current array. -/
theorem ResultAllocation.fill (alloc : ResultAllocation keep s t)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (top : s.regs 2 = child sp) :
    CheckedArrives permissions t (fun a =>
      a.pc = coreRV64EvalScriptBase + 7580 ∧ a.regs 15 = booleanDestination true ∧
      a.regs 26 = booleanLength true ∧ a.regs 25 = headers room.slots ∧
      DepthRegs s.regs a.regs ∧ a.mem = trueSlot s.mem) := by
  have current := alloc.image image
  obtain ⟨_, site, ptr, dest, vec, regs, same⟩ := alloc
  obtain ⟨mapped, ex⟩ := current.interpreter size
  have length : readLE t.mem (child sp + 120) 8 = booleanLength true := by
    rw [same, clearResultSlot, readLE_store64]
  obtain ⟨c, install, test, dst, src, one, len, pos, _, kept, mem⟩ :=
    installResult (bit := true) mapped ex ((regs.1 2 (by decide)).trans top) dest vec
      ptr length (current.boolean size true)
  change CheckedTrace permissions ⟨coreRV64EvalScriptBase + 7526, t.regs, t.mem⟩ c at install
  rw [← site] at install
  obtain ⟨a, next, loc, buf, width, slot, final, after⟩ :=
    copyTrueResult (install.mapped mapped ex.2) ex dst src one len pos
      ((current.trace install).trueByte size)
  rw [← test] at next
  refine ⟨a, install.trans next, loc, buf, width, slot, (regs.trans kept).trans final, ?_⟩
  rw [after, mem, same]
  rfl

/-- The filled vector becomes the only stack item. The real opcode
selects the depth check with the computed memory and saved registers. -/
theorem ResultAllocation.publish (alloc : ResultAllocation keep s t)
    (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (top : s.regs 2 = child sp) (head : s.regs 9 = sp + 56)
    (empty : s.mem = emptyItems m (headers room.slots))
    (op : readLE m (child sp + 204) 4 = 172) :
    CheckedArrives permissions t (fun y =>
      y.pc = coreRV64EvalScriptBase + 3884 ∧ DepthRegs s.regs y.regs ∧
      y.mem = trueStack m) := by
  obtain ⟨a, init, loc, dst, len, pos, saved, written⟩ := alloc.fill image size top
  have last : readLE a.mem (sp + 64) 8 = headers room.slots := by
    rw [written, trueSlot, copiedBoolean, ite_eq_left rfl,
      DisjointRead.read_store (away (by decide)),
      initializedSlot_read _ _ (baseAway (by decide)) (away (by decide)),
      empty, emptyItems, readLE_store64]
  have code : readLE a.mem (child sp + 204) 4 = 172 := by
    rw [written, trueSlot, copiedBoolean, ite_eq_left rfl,
      DisjointRead.read_store (away (by decide)),
      initializedSlot_read _ _ (baseAway (by decide)) (away (by decide)),
      empty, emptyItems, store64, DisjointRead.read_store (away (by decide)), op]
  obtain ⟨mapped, ex⟩ := ((alloc.image image).trace init).interpreter size
  obtain ⟨y, steps, depth, kept, after⟩ :=
    appendCheckSig (bit := true) mapped ex ((saved.1 2 (by decide)).trans top)
      ((saved.1 9 (by decide)).trans head) dst len pos last code
  rw [← loc] at steps
  refine ⟨y, init.trans steps, depth, saved.trans kept, ?_⟩
  rw [after, written, empty]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
