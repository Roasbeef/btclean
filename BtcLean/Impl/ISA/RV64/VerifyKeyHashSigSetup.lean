import BtcLean.Impl.ISA.RV64.VerifyKeyHashSigSelect

/-!
  # Read the signature call arguments from the live RV64 frame

  The caller puts the Boolean output address into the second stack slot.
  It reads the script start, flags, execution-data pointer and checker
  from four earlier spills before writing the caller's error pointer.

  Checked claims:
  * The inverse of three used for stack depth survives this step.
  * The first two registers name the original signature and public key headers.
  * The other four loads observe the original words at offsets 48, 56, 80 and 88.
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

/-- The output pointer goes into the second outgoing stack slot. -/
def sigPointer (m : Memory) : Memory :=
  store64 m (child sp + 8) (child sp + 202)

/-- The outgoing stack slots contain the Script error and Boolean pointers. -/
def sigStack (m : Memory) : Memory :=
  store64 (sigPointer m) (child sp) 0x4000

/-- The two input headers and four frame arguments, before copying the script end
and signature version to their final registers. -/
def SigWords (m : Memory) (array : Word) (r : Nat → Word) : Prop :=
  r 10 = array ∧ r 11 = array + 24 ∧
  r 12 = readLE m (child sp + 48) 8 ∧ r 14 = readLE m (child sp + 80) 8 ∧
  r 15 = readLE m (child sp + 56) 8 ∧ r 16 = readLE m (child sp + 88) 8

/-- The linked setup computes both argument headers and loads all
four spills before the CALL. The depth factor stays in s4. The first
store leaves those loads intact. -/
theorem sigSetup (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (head : r 6 = array) (length : r 15 = 48) (err : r 19 = 0x4000) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7310, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 7338 ∧ SigWords m array t.regs ∧
      DepthRegs r t.regs ∧ t.mem = sigStack m) := by
  rv_window mapped ex
  rv_stores mapped ex as placed with [top, length]
  rw [top, head]
  iterate 4 refine ⟨access (by decide), ?_⟩
  simp (disch := apply away; decide) only [DisjointRead.read_store, err, BitVec.reduceNeg,
    ← BitVec.add_assoc, BitVec.reduceAdd, BitVec.zero_add]
  refine resumeStore ex (writableAt (by decide)) placed ?_
  intro code
  refine ⟨_, .refl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, rfl⟩, rfl⟩
  · rfl
  · exact BitVec.add_comm ..
  · rfl
  · rfl
  · rfl
  · rfl
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
