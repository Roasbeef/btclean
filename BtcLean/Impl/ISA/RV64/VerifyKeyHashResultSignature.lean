import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultKey

/-!
  # Releasing the CHECKSIG signature

  The two stack end writes refer to the same word. The second uses
  the original signature pointer and its stored allocation length.

  Checked claims:
  * The second sized delete is on the full signature allocation.
  * The stack has no remaining items at the linked continuation.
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

/-- The stack end is back at the beginning of the original allocation. -/
def emptyItems (m : Memory) (array : Word) : Memory :=
  store64 m (sp + 64) array

/-- The second end store replaces the first end store entirely. -/
theorem emptyItems_signatureOnly :
    emptyItems (signatureOnly m array) array = emptyItems m array := by
  funext p
  simp only [emptyItems, signatureOnly, store64, storeLE]
  split <;> rfl

/-- The next removal reads the signature and uses the full capacity
from its original vector, even after the two writes to the stack end. -/
theorem releaseSignature {width : Nat} (wide : 48 ≤ width)
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript (signatureOnly m array))
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (first : readLE m (sp + 56) 8 = array)
    (slots : Span permissions.readable array width) (align : array.toNat % 8 = 0)
    (gap : DisjointRead (sp + 64) 8 array width)
    (item : Core.Output.Holds m array ptr (ptr + word signature.length) signature)
    (nz : ptr ≠ 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7398, r, signatureOnly m array⟩
      (fun call =>
        call.pc = coreRV64SizedDeleteBase ∧ call.regs 1 = coreRV64EvalScriptBase + 7438 ∧
        call.regs 10 = ptr ∧ call.regs 11 = word signature.length ∧
        DepthRegs r call.regs ∧ call.mem = emptyItems m array) := by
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
  refine ⟨⟨align, by simpa using slots.field 0 8 (by omega)⟩, ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro changed
  rv_window changed ex
  have firstGap : DisjointRead (sp + 64) 8 array 8 := by
    simpa using gap.field 0 8 (by omega)
  have arg : readLE (signatureOnly m array) array 8 = ptr :=
    (firstGap.read_store _ _).trans item.1.1
  rw [arg, ite_eq_right (by simpa only [beq_iff_eq] using nz)]
  rv_window changed ex
  rw [show (24 : Word) + -8 = 16 from rfl]
  refine ⟨Spend.rvSlot slots align (le_trans (by decide) wide) (by decide)
    (by decide), ?_⟩
  erw [(gap.field 16 8 (by omega)).read_store, signatureOnly,
    (gap.field 16 8 (by omega)).read_store, item.1.2.2, BitVec.add_comm ptr,
    BitVec.add_sub_cancel]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, emptyItems_signatureOnly⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
