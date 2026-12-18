import SailExecuteKeyVerifyCopy

/-!
  # The paired error epilogues

  The stack contains the saved wrapper link above the two
  service spill slots. Read it after both actual responses.

  Checked claims:
  * Both error words and the full message survive the paired
    returns to the original dispatcher.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (below)
open EngineWitness (separate)
open EngineWitness.KeyHash (verifySP checkSP TestedEqual StringReturned ErrorReply)
open Execute (verifyReject)
open Spend (ErrorAt)
open Tokenizer (stringBytes)

set_option maxRecDepth 65536

variable {m stringScratch boxScratch : Memory} {sig h : List UInt8}
  {signature key : Script.Token} {s out u v a b c back : State}

/-- The returned error uses the same measured conversion reply
and preserves both the typed object and its referenced bytes. -/
def ReturnedError (back y : State) : Prop :=
  PairedExit back y btcdRV64ErrorITabBase (EngineWitness.window 5) ∧
    ErrorAt y.mem (EngineWitness.window 5) 21 (EngineWitness.window 6) 21 ∧
    stringBytes y.mem (EngineWitness.window 6) 21 = VerifyMessage.bytes

/-- Each admitted pair of replies returns the original typed
error and its full message to the opcode dispatcher. -/
theorem verifyFailure (copy : ErrorReply boxScratch b c back)
    (reply : StringReturned stringScratch u a b)
    (test : TestedEqual m sig h signature key v s out u) :
    ∃ y, ReturnedError back y := by
  have helper : readLE back.mem checkSP 8 = btcdRV64OpcodeEqualVerifyBase + 68 := by
    exact (copy.read reply (by apply separate <;> decide) (by apply separate <;> decide)
      (by apply separate <;> decide) (by apply separate <;> decide)
      (by apply separate <;> decide)).trans test.bit.saved.1
  have wrapper : readLE back.mem verifySP 8 = btcdRV64DispatchOpcodeBase + 1632 := by
    exact (copy.read reply (by apply separate <;> decide) (by apply separate <;> decide)
      (by apply separate <;> decide) (by apply separate <;> decide)
      (by apply separate <;> decide)).trans (test.bit.saved.2.2.2.trans test.placed.saved.2.2.1)
  have images := test.code.after (copy.kept reply)
  obtain ⟨z, ⟨_, _, _, addr, sp, g, ptr, _, _⟩, spill⟩ := id copy
  have pc := spill.pc.trans addr
  have top := (congrFun spill.regs 2).trans sp
  have thread := (congrFun spill.regs 27).trans g
  have obj := (congrFun spill.regs 10).trans ptr
  obtain ⟨p, endState, path, ret, step, start, stack, g, mem, left, right⟩ :=
    verifyReject (p := booleanPolicy) images.verify.1 (member_access .verify images.verify.2.1)
      top helper (by decide)
      ⟨by decide, below (by decide)⟩
  rw [← pc] at path
  obtain ⟨y, exit⟩ := verifyReturn (u := back) (tag := btcdRV64ErrorITabBase)
    (obj := EngineWitness.window 5)
    ⟨p, endState, path, ret, step, start, stack, g.trans thread, mem, left, right.trans obj⟩
    images wrapper
  have returned := exit.1.2.2.2.2.1
  exact ⟨y, exit, returned.symm ▸ copy.typed,
    returned.symm ▸ copy.message reply⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.verifyFailure

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
