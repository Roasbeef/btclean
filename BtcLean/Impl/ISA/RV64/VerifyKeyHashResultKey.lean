import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseResult

/-!
  # Releasing the CHECKSIG public key

  The operation status is one on both completed signature decisions.
  The interpreter reads the current vector end, shortens the stack
  and prepares a sized delete using the original capacity.

  Checked claims:
  * The linked delete call names the public key allocation and its exact size.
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

/-- Moving the stack end past the key leaves only the signature. -/
def signatureOnly (m : Memory) (array : Word) : Memory :=
  store64 m (sp + 64) (array + 24)

/-- On operation success the linked interpreter drops the key and calls
sized delete on precisely its original backing storage and capacity. -/
theorem releaseKey {last : Word} {width : Nat} (wide : 48 ≤ width)
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (ok : r 10 = 1) (head : r 9 = sp + 56)
    (stack : Core.Output.Header m (sp + 56) array (array + 48) last)
    (slots : Span permissions.readable array width) (align : array.toNat % 8 = 0)
    (gap : DisjointRead (sp + 64) 8 array width)
    (item : Core.Output.Holds m (array + 24) address (address + word key.length) key)
    (nz : address ≠ 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7352, r, m⟩ (fun call =>
      call.pc = coreRV64SizedDeleteBase ∧ call.regs 1 = coreRV64EvalScriptBase + 7398 ∧
      call.regs 10 = address ∧ call.regs 11 = word key.length ∧
      DepthRegs r call.regs ∧ call.mem = signatureOnly m array) := by
  rv_window mapped ex
  rw [ok, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [head]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [stack.1, stack.2.1, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [head, show (48 : Word) + -24 = 24 from rfl]
  refine ⟨Spend.rvSlot slots align (le_trans (by decide) wide) (by decide)
    (by decide), ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro changed
  rv_window changed ex
  rw [item.1.1, ite_eq_right (by simpa only [beq_iff_eq] using nz)]
  rv_window changed ex
  rw [show (48 : Word) + -8 = 40 from rfl]
  refine ⟨Spend.rvSlot slots align (le_trans (by decide) wide) (by decide)
    (by decide), ?_⟩
  have cap := item.1.2.2
  rw [BitVec.add_assoc, show (24 : Word) + 16 = 40 from rfl] at cap
  erw [(gap.field 40 8 (by omega)).read_store, cap, BitVec.add_comm address,
    BitVec.add_sub_cancel]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
