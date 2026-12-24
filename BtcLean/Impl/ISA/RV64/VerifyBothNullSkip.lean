import BtcLean.Impl.ISA.RV64.VerifyKeyHashNullSkip

/-!
  # Consuming an empty RV64 public key

  After EvalChecksig clears the signature result byte and returns
  success, the interpreter removes the key header. A null pointer
  skips the sized delete.

  Checked claims:
  * The linked continuation reaches the signature pop with one
    item left and the loop registers intact.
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

/-- The null second header bypasses the key delete. The first item
and the interpreter loop remain available for the signature pop. -/
theorem skipNullKey
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (ok : r 10 = 1) (head : r 9 = sp + 56)
    (stack : Core.Output.Header m (sp + 56) array (array + 48) (array + 96))
    (slots : Span permissions.readable array 96) (align : array.toNat % 8 = 0)
    (empty : readLE m (array + 24) 8 = 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7352, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 7402 ∧ t.regs 13 = array ∧
      t.regs 15 = array + 24 ∧ DepthRegs r t.regs ∧
      t.mem = signatureOnly m array) := by
  rv_window mapped ex
  rw [ok, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [head]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [stack.1, stack.2.1, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [head, show (48 : Word) + -24 = 24 from rfl]
  refine ⟨Spend.rvSlot slots align (by decide) (by decide) (by decide), ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro changed
  rv_window changed ex
  rw [empty, ite_eq_left (by simp)]
  refine ⟨_, .refl, rfl, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
