import RattleVerifyNull
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodVerifiedRoute

/-!
  # The public decision across both destructors

  The saved copy, status and actual stack payloads are fixed
  before the last release. The response doubles as the initial
  state of the processor proof.

  Checked claims:
  * The checked main destructor feeds twelve cycles on its own reply.
  * The caller observes the same status and the same protected bytes.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open VerifyWitness (sp)
open Core.StackItems (Items)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {ok : Bool} {array code : Word} {items : Items}
  {s main : State}

/-- The response to the last array delete is the state where Rattle
starts. Its twelve cycles end at the actual checked RET result. -/
def DeletedReturn (flags : Script.Flags) (ok : Bool) (array : Word)
    (items : Items) (main back out : State) : Prop :=
  StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array 4 items main back ∧
    RetireRun flags ok back out

/-- The status and every protected byte outside the frame survive
both the stack releases and the guarded return. -/
theorem LastStack.decision (h : LastStack flags ok array items main)
    (route : Routed s.mem main.mem sp (flagRegisters flags 9) code) :
    ∃ back out, DeletedReturn flags ok array items main back out ∧
      Decided (flagRegisters flags) live s.mem sp 0x6000 0x5000 code ok out := by
  obtain ⟨back, deleted, ready, kept⟩ := h
  obtain ⟨out, run⟩ := ready.run
  have saved := run
  obtain ⟨_, _, _, mem, pc, tls, regs, val⟩ := run
  refine ⟨back, out, ⟨deleted, saved⟩, pc, tls, regs, val, ?_, ?_⟩
  · intro nz
    rw [mem, show flagRegisters flags 9 = registers 9 from rfl,
      kept _ _ (held (a := registers 9) (by decide))
      ((statusSlot nz).2.flip.storeField 1864 104 (by decide))]
    exact route.status statusSlot nz
  intro a k area outside
  rw [mem]
  exact (kept a k area (outside.1.storeField 1864 104 (by decide))).trans
    (route.preserved a k outside)

#assert_axioms DeletedReturn
#assert_axioms LastStack.decision

end BtcLean.Impl.ISA.X86.Rattle
