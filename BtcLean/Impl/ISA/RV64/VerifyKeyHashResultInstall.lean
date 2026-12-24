import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultVector

/-!
  # Loading the Boolean data after initializing the vector

  Both result shapes converge at the three pointer stores. A second
  read of the linked header checks how many bytes to copy.

  Checked claims:
  * Both initializations retain the source, length and the precise slot.
  * The empty copy takes no payload load or store.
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

/-- The linked initialization writes all three header words, reloads
the exact source length and takes the short copy branch. -/
theorem installResult {bit : Bool}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (slot : r 25 = headers room.slots)
    (source : r 26 = booleanVector bit)
    (ptr : (if bit then r 10 else r 15) = booleanDestination bit)
    (size : readLE m (child sp + 120) 8 = booleanLength bit)
    (header : Core.Output.Header m (booleanVector bit) (booleanStart bit)
      (booleanStart bit + booleanLength bit) (booleanStart bit + booleanLength bit)) :
    CheckedArrives permissions
      ⟨coreRV64EvalScriptBase + (if bit then 7526 else 7528), r, m⟩ (fun t =>
        t.pc = coreRV64EvalScriptBase + 7562 ∧ t.regs 15 = booleanDestination bit ∧
        t.regs 11 = booleanStart bit ∧ t.regs 14 = 1 ∧ t.regs 26 = booleanLength bit ∧
        t.regs 25 = headers room.slots ∧ t.regs 8 = r 8 ∧
        DepthRegs r t.regs ∧ t.mem = resultVector m bit) := by
  have loaded := resultVector_source header
  simp only [resultVector, store64] at loaded
  cases bit
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at ptr ⊢
    rv_window mapped ex
    rw [top, size]
    refine ⟨access (by decide), ?_⟩
    rv_slots mapped ex as written with [slot, ptr]
    rw [source]
    refine ⟨access (by decide), access (by decide), ?_⟩
    rw [BitVec.add_comm (booleanLength _) (booleanDestination _), loaded.1, loaded.2.1,
      ite_eq_right (by decide)]
    refine ⟨_, .refl, rfl, by first | rfl | exact ptr, rfl, rfl, rfl, slot, rfl, ⟨?_, rfl⟩, rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- The empty static vector makes the interpreter skip the byte copy,
leaving null data and an unmodified destination header. -/
theorem skipEmptyResult
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (dst : r 15 = 0) (one : r 14 = 1) (len : r 26 = 0) (slot : r 25 = headers room.slots) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7562, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 7580 ∧ t.regs 15 = 0 ∧ t.regs 26 = 0 ∧
      t.regs 25 = headers room.slots ∧ DepthRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rv_window mapped ex
  rw [len, one, ite_eq_right (by decide)]
  rv_window mapped ex
  exact ⟨_, .refl, rfl, dst, len, slot, ⟨fun _ _ => rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
