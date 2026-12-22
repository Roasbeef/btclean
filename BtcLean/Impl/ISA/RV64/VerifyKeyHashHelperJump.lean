import BtcLean.Impl.ISA.RV64.VerifyKeyHashHelperCopy

/-!
  # The second CScript in RV64 EvalChecksig

  Base signatures build the push to remove from the script before
  checking the two encodings.

  Checked claims:
  * The helper passes a blank CScript and the original signature vector.
  * The call targets the pinned builder and preserves the held registers.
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

/-- The fresh CScript can hold 28 inline bytes and its length is zero. -/
def BlankPush (m : Memory) : Prop :=
  readLE m (checkFrame + 88) 8 = 0 ∧ readLE m (checkFrame + 96) 8 = 0 ∧
  readLE m (checkFrame + 104) 8 = 0 ∧ readLE m (checkFrame + 112) 8 = 0 ∧
  readLE m (checkFrame + 116) 4 = 0

private theorem upperZero (m : Memory) :
    readLE (storeLE 8 m (checkFrame + 112) 0) (checkFrame + 116) 4 = 0 := by
  simp (config := { decide := true }) only [readLE, storeLE, ↓reduceIte]

/-- Base signatures take the deletion path. The linked helper initializes
a second inline CScript and passes it with the original signature vector
to the pinned push builder. -/
theorem jumpToBuilder {bits : Word}
    (mapped : Text.Mapped coreRV64EvalCheckSigBase coreRV64EvalCheckSig m)
    (ex : TextAccess permissions coreRV64EvalCheckSigBase coreRV64EvalCheckSig.size)
    (regs : CheckLive array r bits) :
    CheckedArrives permissions ⟨coreRV64EvalCheckSigBase + 366, r, m⟩ (fun t =>
      t.pc = coreRV64BuildSignatureScriptBase ∧ t.regs 1 = coreRV64EvalCheckSigBase + 388 ∧
      t.regs 10 = checkFrame + 88 ∧ t.regs 11 = array ∧
      (∀ j, j ∉ [1, 10, 11] → t.regs j = r j) ∧ BlankPush t.mem ∧
      Framed m t.mem (checkFrame + 88) 32) := by
  have top := regs.1
  rv_window mapped ex
  rw [regs.2.1, ite_eq_right (by decide)]
  rv_window mapped ex
  rv_stores mapped ex as last with [top]
  refine ⟨_, .refl, rfl, rfl, rfl, regs.2.2.2.1, ?_, ?_, ?_⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp (disch := omega) only [put_apply, ite_eq_right]
  · simp (disch := decide) only [BlankPush, DisjointRead.read_field,
      Scan.read_eight, true_and, upperZero]
  · intro a n gap
    erw [(gap.storeField 24 8 (by decide)).read_store, (gap.storeField 16 8 (by decide)).read_store,
      (gap.storeField 8 8 (by decide)).read_store, (gap.storeField 0 8 (by decide)).read_store]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
