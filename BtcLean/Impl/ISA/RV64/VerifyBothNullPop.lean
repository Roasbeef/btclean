import BtcLean.Impl.ISA.RV64.VerifyBothNullSkip

/-!
  # The RV64 signature pop after a null key

  Skipping the delete also skips the reload of the begin and end
  pointers. The next comparison uses the registers established by
  the key pop.

  Checked claims:
  * A null signature reaches selection without any delete.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open VerifySequenceFixture (writable)
open Eval.Dup (LoopRegs)
open TokenizerImages (coreRV64SizedDeleteBase)

/-- If both payloads are empty, the checked continuation reaches
selection with the original array empty and no service call. -/
theorem skipBothNull
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript (signatureOnly m array))
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (bottom : r 13 = array) (endAt : r 15 = array + 24)
    (slots : Span permissions.readable array 96) (align : array.toNat % 8 = 0)
    (gap : DisjointRead (sp + 64) 8 array 96) (empty : readLE m array 8 = 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7402, r, signatureOnly m array⟩
      (fun t => t.pc = coreRV64EvalScriptBase + 7442 ∧ t.regs 25 = array ∧
        DepthRegs r t.regs ∧ t.mem = emptyItems m array) := by
  rv_window mapped ex
  rw [endAt, bottom, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [head, endAt, BitVec.add_assoc, show (24 : Word) + -24 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨⟨align, by simpa using slots.field 0 8 (by decide)⟩, ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro changed
  rv_window changed ex
  have firstGap : DisjointRead (sp + 64) 8 array 8 := by
    simpa using gap.field 0 8 (by decide)
  have arg : readLE (signatureOnly m array) array 8 = 0 :=
    (firstGap.read_store _ _).trans empty
  rw [arg, ite_eq_left (by simp)]
  refine ⟨_, .refl, rfl, rfl, ⟨?_, rfl⟩, emptyItems_signatureOnly⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
