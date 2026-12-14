import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanBuffer

/-!
  # Initialize the RV64 equality result

  The allocator returns one instruction before the empty branch
  rejoins the same sequence of stores and source loads.

  Checked claims:
  * Both branches install the checked result header and select the short copy.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

set_option maxHeartbeats 1600000 in
-- Both entry points decode their stores and the subsequent source loads.
/-- Core fills the three fields of the result header and then
selects the short-copy branch from the static source's length.
The saved comparison bit stays in s0. -/
theorem installBoolean {bit : Bool}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (slot : r 25 = headers 4 + 48)
    (source : r 26 = booleanVector bit)
    (ptr : (if bit then r 10 else r 15) = booleanDestination bit)
    (size : readLE m (child sp + 120) 8 = booleanLength bit)
    (header : Core.Output.Header m (booleanVector bit) (booleanStart bit)
      (booleanStart bit + booleanLength bit) (booleanStart bit + booleanLength bit)) :
    CheckedArrives permissions
      ⟨coreRV64EvalScriptBase + (if bit then 6354 else 6356), r, m⟩ (fun t =>
        t.pc = coreRV64EvalScriptBase + 6390 ∧ t.regs 15 = booleanDestination bit ∧
        t.regs 11 = booleanStart bit ∧ t.regs 14 = 1 ∧ t.regs 26 = booleanLength bit ∧
        t.regs 25 = headers 4 + 48 ∧ t.regs 8 = r 8 ∧
        DepthRegs r t.regs ∧ t.mem = installedBoolean m bit) := by
  have loaded := installedBoolean_source header
  cases bit
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte] at ptr ⊢
    rv_window mapped ex
    rw [top, size]
    refine ⟨access (by decide), ?_⟩
    rv_stores mapped ex as written with [slot, ptr]
    rw [source]
    refine ⟨access (by decide), access (by decide), ?_⟩
    erw [loaded.1, loaded.2.1, ite_eq_right (by decide)]
    refine ⟨_, .refl, rfl, by first | rfl | exact ptr, rfl, rfl, rfl, slot, rfl, ⟨?_, rfl⟩, rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
