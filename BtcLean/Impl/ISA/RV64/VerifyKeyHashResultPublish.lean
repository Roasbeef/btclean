import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultInstall

/-!
  # Publishing the single CHECKSIG stack element

  The saved opcode selects CHECKSIG and skips the extra VERIFY test.
  The depth calculation uses the inverse loaded by the original
  selector, now restored through the complete chain of calls.

  Checked claims:
  * The two publication stores advance each vector end by its correct amount.
  * One occupied slot with an empty alternate stack passes the depth test.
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

open Core.SequencePool (headers payload)
open TokenizerImages (coreRV64OperatorNewBase)
open VerifySequencePool (respond)
open Eval.Dup (LoopRegs)

variable {bit : Bool}

variable [room : StackRoom (BitVec 64)]

/-- Publish the exact length of the new first element, then advance
the main stack end by a single slot. -/
def appendResult (m : Memory) (bit : Bool) : Memory :=
  store64 (store64 m (headers room.slots + 8) (booleanDestination bit + booleanLength bit))
    (sp + 64) (headers room.slots + 24)

/-- The linked publication advances the main stack by one slot and
takes the CHECKSIG branch because the original opcode is 172. -/
theorem appendCheckSig
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (head : r 9 = sp + 56) (dst : r 15 = booleanDestination bit)
    (len : r 26 = booleanLength bit) (slot : r 25 = headers room.slots)
    (last : readLE m (sp + 64) 8 = headers room.slots)
    (code : readLE m (child sp + 204) 4 = 172) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7580, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 3884 ∧ DepthRegs r t.regs ∧
      t.mem = appendResult m bit) := by
  rv_window mapped ex
  rw [head, show sp + 56 + 8 = sp + 64 from rfl, last]
  refine ⟨access (by decide), ?_⟩
  rv_slots mapped ex as written with [slot, head, dst, len]
  rw [top]
  refine ⟨access (by decide), ?_⟩
  have first : DisjointRead (sp + 64) 8 (child sp + 204) 4 := away (by decide)
  have second : DisjointRead (headers room.slots + 8) 8 (child sp + 204) 4 :=
    slotAway (by decide)
  erw [first.read_store, second.read_store, code, ite_eq_left (by decide)]
  refine ⟨_, .refl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

omit room in
/-- CHECKSIG leaves one slot active. The real depth computation
counts that slot, includes the empty altstack and continues the loop. -/
theorem checkResultDepth {last : Word}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (head : r 9 = sp + 56) (inv : r 20 = 0xaaaaaaaaaaaaaaab)
    (stack : Core.Output.Header m (sp + 56) array (array + 24) last)
    (first : readLE m (child sp + 336) 8 = 0) (stop : readLE m (child sp + 344) 8 = 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 3884, r, m⟩ (fun v =>
      v.pc = coreRV64EvalScriptBase + 508 ∧ LoopRegs r v.regs ∧ v.mem = m) := by
  rv_window mapped ex
  rw [top, head, inv]
  iterate 4 refine ⟨access (by decide), ?_⟩
  erw [stack.1, stack.2.1, first, stop]
  rv_window mapped ex
  rw [inv, BitVec.add_comm array, BitVec.add_sub_cancel, ite_eq_left (by decide)]
  refine ⟨_, .refl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
