import SailExecuteReturn
import SailExecuteExample

/-!
  # The concrete two-push Execute return in Sail

  The selected locking script pushes zero directly and one through
  PUSHDATA1. The pop must use the second slot. CheckErrorCondition
  returns nil, leaving one item on the main stack.

  Checked claims:
  * This entry satisfies the paired spend theorem for input zero.
  * The paired path consumes the second item after the reached DropN
    conversion and returns to 0x5000 with a nil error and depth one.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

namespace PushFixture

open EngineWitness (old live respond)
open EngineWitness.Push (regs memory)
open Spend

/-- The original concrete engine and responder give the paired
scriptCheck verdict for the selected input and its spent output. -/
theorem agrees :
    PairedExecute ram live respond memory regs old entry.script entry.cap 0x5000
      PushExample.bytes PushExample.tokens
      (Script.scriptCheck PositiveExample.flags PushExample.coins
        PositiveExample.index PositiveExample.tx) :=
  paired_executeSpend ordinary PositiveExample.flags PushExample.ordered
    PushExample.selected.1 PushExample.selected.2.2 PushExample.selected.2.1
    PushExample.pk PushExample.seq (by decide) (by decide) (by decide)
    PositiveExample.allowed entry machine

/-- The two actual slice headers precede the paired positive pop.
The condition check returns through the loop and wrapper to 0x5000
with both error words zero and a single remaining stack item. -/
theorem returned :
    ∃ s t during u v w,
      NewEngine.Returned ram live respond old (EngineWitness.window 0) (EngineWitness.window 1)
        (EngineWitness.window 2) (EngineWitness.window 3) regs memory entry.script 0 entry.cap s ∧
      PairedConstructor ram live respond old (EngineWitness.window 0) (EngineWitness.window 1)
        (EngineWitness.window 2) (EngineWitness.window 3) memory regs s ∧
      PairedPush ram live memory regs old (EngineWitness.window 0)
        (EngineWitness.window 2) 0x5000 PushExample.bytes PushExample.tokens s t ∧
      NewEngine.SliceAt t.mem (EngineWitness.window 2) 0x1001 1 4 ∧ t.mem 0x1001 = 0 ∧
      NewEngine.SliceAt t.mem (EngineWitness.window 2 + 24) 0x1004 1 1 ∧ t.mem 0x1004 = 1 ∧
      PairedConversion ram ReturnImages during respond (btcdRV64DropNBase + 82)
        28 0x5b0457 46 t u ∧
      Relation.ReflTransGen (PairedIn ram ReturnImages) u v ∧
      Execute.PoppedStack u.mem (Execute.base old) (EngineWitness.window 0) (regs 27) 1 true v ∧
      PairedReturnIn ram ReturnImages v (· = w) ∧
      PairedReturnIn ram ReturnImages w (fun out =>
        out.pc = 0x5000 ∧ out.regs 10 = 0 ∧ out.regs 11 = 0 ∧
        readLE out.mem (EngineWitness.window 0 + 296) 8 = 1) := by
  have proof := agrees
  rw [PushExample.accepted] at proof
  obtain ⟨_, _, _, _, s, t, ret, constructed, path, tail⟩ := proof
  obtain ⟨rfl, rfl, rfl, rfl⟩ := EngineWitness.returnedPtrs ret
  have first := path.2.2.1 0 (by decide)
  have second := path.2.2.1 1 (by decide)
  obtain ⟨during, u, v, _, _, box, _, scan, popped, w, _, check, done⟩ := tail
  obtain ⟨before, out, run, decoded, last, pc, _, _, nil, depth, _⟩ := done
  have reply : out.regs 10 = 0 ∧ out.regs 11 = 0 := nil
  exact ⟨s, t, during, u, v, w, ret, constructed, path, first.1, first.2.1 0 (by decide),
    second.1, second.2.1 0 (by decide), box, scan, popped, check, before, out, run, decoded,
    last, pc, reply.1, reply.2, depth⟩

end PushFixture

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PushFixture.agrees
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.PushFixture.returned

end BtcLean.Impl.ISA.RV64.SailCheck
