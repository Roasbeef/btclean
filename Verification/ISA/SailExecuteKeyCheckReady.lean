import SailExecuteKeyVerifyWitness
import BtcLean.Impl.ISA.RV64.EngineWitnessLockedCheckSig

/-!
  # The paired loop after a matching key commitment

  The nil error returns from the same charged equality call.
  Retain the exact next ordinal store so the two input items
  and the selected transaction can be read again.

  Checked claims:
  * With matching hashes the next Step reads the final CHECKSIG
    byte, with both original items still on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (Segment separate)
open Execute (PushControl PriorSlots priorSlots_index)
open EngineWitness.KeyHash (EqualCall VerifiedEqual CheckReady lockingContextIn)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {s u v w out result y : State} {left right : Memory}

/-- After the equality handler succeeds, the paired Step and loop
prepare the last opcode, preserving both unlocking items. -/
theorem Locking.checkReady (lock : Locking m i sig h)
    (installed : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (call : EqualCall m i sig h signature key w v)
    (done : VerifiedEqual m sig h signature key v s out u y left right)
    (exit : DispatcherExit y result) (size : h.length = 20)
    (same : Hash160.hash160 key.data = h) :
    ∃ z, Advanced result z ∧ CheckReady m i sig h signature key result z ∧
      z.mem (0x9000 + word 24) = 172 ∧
      z.mem = storeLE 8 result.mem (EngineWitness.window 0 + 160) 4 := by
  have context := (lockingContextIn size installed).2
  have after := exit.1.after done same call (EngineWitness.DigestLayout.setupIn installed).1
    (EngineWitness.DigestLayout.imageIn installed) context
  obtain ⟨z, path, stored, ready⟩ := lock.advance after size (by decide) (by decide)
  obtain ⟨mid, ret, pc, no, nil, val, trace, _⟩ := id path
  have sep : DisjointRead (EngineWitness.window 0) 440 (EngineWitness.window 2)
      (24 * 1003) := separate (by decide) (by decide) (by decide)
  have slots : PriorSlots (EngineWitness.window 2) 2 y.mem z.mem := by
    rw [stored, exit.1.2.2.2.2.1]
    exact priorSlots_index sep (by decide) _ _
  obtain ⟨_, _, _, _, _, start, built, control⟩ := call
  have current : CheckReady m i sig h signature key result z := by
    refine ⟨⟨mid, ret, pc, no, nil, val, trace⟩, ready,
      done.first.keep slots (by decide) ready.kept,
      done.second.keep slots (by decide) ready.kept, start, built,
      (control.trans done.higher.control).trans ?_⟩
    rw [stored, exit.1.2.2.2.2.1]
    exact PushControl.ordinalStore ..
  exact ⟨z, path, current, current.nextByte context size, stored⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Locking.checkReady

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
