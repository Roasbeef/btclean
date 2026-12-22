import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullBuilt
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReturned
import BtcLean.Impl.ISA.RV64.VerifyKeyHashAfterPattern

/-!
  # The RV64 FindAndDelete call for OP_0

  The builder's one-byte [0] pattern enters the same scanner used for
  longer pushes. The scanner only compares at opcode boundaries and
  therefore never deletes a zero byte inside the key hash.

  Checked claims:
  * The checker calls FindAndDelete with the two measured scripts.
  * The finite scan returns the complete unchanged 25-byte locking program.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (live kept access imageIndex executable)
open Core.SequencePool (reader)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {hash key : List UInt8} {address array bits : Word}
  {r q : Nat → Word} {m heap : Memory} {s t u v w b y z out : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The measured builder return passes the locking script and OP_0 object
to the linked deletion routine without further writes. -/
theorem NullBuilt.invoke (h : NullBuilt hash array t out bits) (size : hash.length = 20) :
    ∃ z, AtDelete array out z bits := by
  have code := h.inputs.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  have live := h.live
  have run : CheckedArrives permissions
      ⟨coreRV64EvalCheckSigBase + 388, out.regs, out.mem⟩ (fun z =>
        z.pc = coreRV64FindAndDeleteBase ∧ z.regs 1 = coreRV64EvalCheckSigBase + 396 ∧
        z.regs 10 = checkFrame + 56 ∧ z.regs 11 = pushObject ∧ CheckLive array z.regs bits ∧
        z.regs 3 = out.regs 3 ∧ z.regs 4 = out.regs 4 ∧ z.mem = out.mem) := by
    rv_window code ex
    refine ⟨_, .refl, rfl, rfl, ?_, h.object, ?_, rfl, rfl, rfl⟩
    · exact congrArg (· + 56) live.1
    obtain ⟨top, a, b, c, d, e, f, g, j⟩ := live
    exact ⟨top, a, b, c, d, e, f, g, j⟩
  rw [← h.pc] at run
  obtain ⟨z, path, pc, link, first, second, saved, gp, tp, mem⟩ := run
  exact ⟨z, path, pc, link, ⟨first, second⟩, saved, ⟨gp, tp⟩, mem⟩

/-- The original scanner returns normally for the empty signature's
one-byte pattern and supplies its independent deletion result. -/
theorem NullBuilt.deleted (h : NullBuilt hash array t out bits)
    (call : AtDelete array out z bits) (size : hash.length = 20) :
    ∃ done, Deleted hash [] z done := by
  have inputs : DeleteInputs hash [] pushObject z.mem := call.mem.symm ▸ h.inputs
  obtain ⟨loop, path, frame, start⟩ := call.begin inputs size
  obtain ⟨test, run, same, pc, regs, view⟩ := start.first size
  have first : DeleteScan hash [] [] pushObject 0 0 198 z test :=
    ⟨(DeleteSteps.checked path).trans run, deleteFrames frame same, pc, regs, view, by simp⟩
  obtain ⟨_, full⟩ := first.complete size (by decide)
  obtain ⟨_, ready⟩ := full.ready size (by decide)
  exact ready.returned call size inputs.guard

/-- An OP_0 pattern has no match in the five-opcode locking script,
including when the commitment contains zero bytes. -/
theorem Deleted.unchangedNull (h : Deleted hash [] z y) (size : hash.length = 20) :
    y.regs 10 = 0 ∧ readLE y.mem (checkFrame + 84) 4 = 25 ∧
      Core.ScriptRange y.mem (lockAt 0) (lockAt 25) (Script.payToPubKeyHashScript hash) := by
  have ne : ([] : List UInt8) ≠ hash := by rintro rfl; contradiction
  have count := h.count
  have bound : ([] : List UInt8).length ≤ 520 := by decide
  rw [(Spend.keyHashDeletion_count size bound).1, ite_eq_right ne] at count
  have output := h.output
  rw [Spend.findAndDelete_keyHashCode size, Spend.keyHashCode, ite_eq_right ne] at output
  have width := Spend.keyHashLength size
  have len := output.length
  have code := output.script
  rw [width] at len code
  exact ⟨count, len, code⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
