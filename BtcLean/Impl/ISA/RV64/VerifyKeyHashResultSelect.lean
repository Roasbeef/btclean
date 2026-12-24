import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultConsume

/-!
  # Selecting the CHECKSIG result vector

  The interpreter has four available slots once it consumes both inputs.
  The destination stays within this allocation for either signature decision.

  Checked claims:
  * The actual decision byte selects the linked true or false vector.
  * Both cases take the spare capacity branch.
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

/-- The interpreter has room in the old vector after removing both
operands. The loaded decision byte selects the corresponding Boolean. -/
theorem selectResult (bit : Bool) {last : Word} (spare : array ≠ last)
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (head : r 9 = sp + 56)
    (value : readLE m (child sp + 202) 1 = if bit then 1 else 0)
    (stack : Core.Output.Header m (sp + 56) array array last) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7438, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 7474 ∧ t.regs 25 = array ∧
      t.regs 26 = booleanVector bit ∧ t.regs 8 = booleanLength bit ∧
      DepthRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [top, head]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [stack.2.1, value]
  cases bit <;> (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  all_goals
    rv_window mapped ex
    rw [head]
    refine ⟨access (by decide), ?_⟩
    rw [stack.2.2, ite_eq_left (by simpa using spare.symm)]
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The interpreter uses the decision from this helper after releasing both operands. -/
theorem OperandsReleased.selectWith {ctx : LoopFrame} {bit : Bool}
    (h : OperandsReleased signature key ptr address array s t)
    (result : FramedResult hash signature key ptr address array bit s ctx)
    (size : hash.length = 20) :
    CheckedArrives permissions t (fun u =>
      u.pc = coreRV64EvalScriptBase + 7474 ∧ u.regs 25 = array ∧
      u.regs 26 = booleanVector bit ∧ u.regs 8 = booleanLength bit ∧
      DepthRegs t.regs u.regs ∧ u.mem = t.mem) := by
  obtain ⟨_, a, b⟩ := h.path
  obtain ⟨image, ex⟩ := (b.image (a.image result.active.image)).interpreter size
  obtain ⟨_, dst, _, regs⟩ := result.active.regs
  have header : Core.Output.Header t.mem (sp + 56) array array (array + 96) := by
    rw [h.mem, emptyItems]
    exact result.active.store.header.setFinish _
  have value := result.byte
  have newValue : readLE t.mem (child sp + 202) 1 = if bit then 1 else 0 := by
    rw [h.mem, emptyItems, store64, DisjointRead.read_store (away (by decide))]
    exact value
  have next := selectResult bit (by simp) image ex ((h.regs.1 2 (by decide)).trans regs.1.1)
    ((h.regs.1 9 (by decide)).trans (regs.1.2.2.2.1.trans dst)) newValue header
  rw [← h.pc] at next
  exact next

/-- After the two sized deletes, only the end field was overwritten.
The four slots and decision byte are still accessible. -/
theorem OperandsReleased.select {bit : Bool}
    (h : OperandsReleased signature key ptr address array s t)
    (result : AtResult hash signature key ptr address array bit s)
    (size : hash.length = 20) :
    CheckedArrives permissions t (fun u =>
      u.pc = coreRV64EvalScriptBase + 7474 ∧ u.regs 25 = array ∧
      u.regs 26 = booleanVector bit ∧ u.regs 8 = booleanLength bit ∧
      DepthRegs t.regs u.regs ∧ u.mem = t.mem) := by
  exact h.selectWith result.framed size

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
