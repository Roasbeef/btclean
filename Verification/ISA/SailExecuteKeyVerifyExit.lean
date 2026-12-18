import SailExecuteKeyBooleanWitness

/-!
  # The two paired EQUALVERIFY epilogues

  Both outcomes restore the same saved links. Capture the error
  interface at the helper return and again in the dispatcher.

  Checked claims:
  * The wrapper propagates the helper's two words.
  * A true comparison returns two zeros.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram below)
open EngineWitness.KeyHash (EqualCode verifySP CheckedBit VerifyBack VerifyExit)
open Execute (verifyMatch leaveVerify)

set_option maxRecDepth 65536

variable {s out u : State} {tag obj : Word}

/-- The helper and wrapper return on paired instructions through
the same link and supply both words of the error interface. -/
def PairedExit (u y : State) (tag obj : Word) : Prop :=
  VerifyExit u y tag obj ∧
    ∃ a, PairedReturnIn ram BooleanImages u (· = a) ∧ VerifyBack u.mem tag obj a ∧
      PairedReturnIn ram BooleanImages a (· = y)

/-- The saved dispatcher link survives either helper return.
Both linked epilogues return on the paired images. -/
theorem verifyReturn (body : Returns booleanPolicy u (VerifyBack u.mem tag obj))
    (code : EqualCode u.mem)
    (saved : readLE u.mem verifySP 8 = btcdRV64DispatchOpcodeBase + 1632) :
    ∃ y, PairedExit u y tag obj := by
  have loaded := booleanLoaded code
  obtain ⟨p, a, path, ret, step, result⟩ := body
  obtain ⟨pc, sp, g, mem, left, right⟩ := id result
  have inCaller : Loaded ram BooleanImages a.mem := mem.symm ▸ loaded
  obtain ⟨ex, text, _⟩ := inCaller _ _ .handler
  obtain ⟨q, y, trace, decoded, last, back, top, tg, heap, first, second⟩ :=
    leaveVerify (p := booleanPolicy) (r := a.regs) text (member_access .handler ex) sp
      (mem.symm ▸ saved) (by decide) ⟨by decide, below (by decide)⟩
  rw [← pc] at trace
  obtain ⟨before, paired⟩ := booleanReturn (t := a) loaded ⟨p, a, path, ret, step, rfl⟩
  obtain ⟨after, done⟩ := booleanReturn (t := y) inCaller ⟨q, y, trace, decoded, last, rfl⟩
  exact ⟨y, ⟨⟨a, before, result, after⟩, back, top, tg.trans g,
    heap.trans mem, first.trans left, second.trans right⟩, a, paired, result, done⟩

/-- A measured true bit returns the nil interface through the
two paired epilogues. -/
theorem verifySuccess (bit : CheckedBit s out u) (code : EqualCode u.mem)
    (saved : readLE out.mem verifySP 8 = btcdRV64DispatchOpcodeBase + 1632)
    (yes : s.regs 10 = 1) : ∃ y, PairedExit u y 0 0 := by
  obtain ⟨_, pc, top, thread, result, nil, _⟩ := id bit
  obtain ⟨p, a, path, ret, step, start, stack, g, mem, left, right⟩ :=
    verifyMatch (p := booleanPolicy) code.verify.1 (member_access .verify code.verify.2.1)
      top nil (result.trans yes) bit.saved.1 (by decide) ⟨by decide, below (by decide)⟩
  rw [← pc] at path
  exact verifyReturn ⟨p, a, path, ret, step, start, stack, g.trans thread, mem, left, right⟩
    code (bit.saved.2.2.2.trans saved)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.verifyReturn
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.verifySuccess

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
