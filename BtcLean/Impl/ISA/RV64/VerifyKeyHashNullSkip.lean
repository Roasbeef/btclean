import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultSignature

/-!
  # Consuming the null RV64 signature

  The public key release has already shortened the stack to one
  element. The next instruction sequence tests the remaining slot,
  sets the depth to zero and branches past the second delete.

  Checked claims:
  * A null payload reaches result selection without a service call.
  * The two writes to the end pointer leave the original array empty.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifyWitness (sp)
open VerifySequenceFixture (access writable)

set_option maxRecDepth 65536

variable {array : Word} {m : Memory} {r : Nat → Word}

/-- After releasing the public key the interpreter consumes OP_0 by
updating the stack end and testing the null first pointer. -/
theorem skipNullSignature
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript (signatureOnly m array))
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (first : readLE m (sp + 56) 8 = array)
    (slots : Span permissions.readable array 96) (align : array.toNat % 8 = 0)
    (gap : DisjointRead (sp + 64) 8 array 96) (empty : readLE m array 8 = 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7398, r, signatureOnly m array⟩
      (fun t => t.pc = coreRV64EvalScriptBase + 7442 ∧ t.regs 25 = array ∧
        DepthRegs r t.regs ∧ t.mem = emptyItems m array) := by
  have endAt : readLE (signatureOnly m array) (sp + 56 + 8) 8 = array + 24 :=
    readLE_store64 m (sp + 64) (array + 24)
  have bottom : readLE (signatureOnly m array) (sp + 56) 8 = array := by
    rw [signatureOnly, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact first
  rv_window mapped ex
  rw [head]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [endAt, bottom, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [head, show (24 : Word) + -24 = 0#64 from rfl, BitVec.add_zero]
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
