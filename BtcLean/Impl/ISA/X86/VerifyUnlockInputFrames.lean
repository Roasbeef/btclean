import BtcLean.Impl.ISA.X86.VerifyUnlockInputSelected

/-!
  # Arbitrary caller bytes across the input loop

  The saved registers and signature data remain outside the loop's
  scratch and writer fields, even over arbitrary intervening records.

  Checked claims:
  * Every complete input before and after the signing input keeps
    the same disjoint frame.
  * The selected outpoint retains every byte outside the combined
    reader, writer and caller-local span.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {size : hash.length = 20} {work : Nat → Fin 4 → Memory} {x : TxIn}

/-- The count caller and helper together preserve all protected reads. -/
theorem InputLength.frame {link : Word}
    (h : InputLength s call out link n bytes first second) : InputFrame s.mem out.mem := by
  obtain ⟨_, exit⟩ := h.2.2.1.exit
  exact h.2.2.2.trans (InputFrame.compact exit.frame)

/-- The empty script touches only the count path's local storage. -/
theorem EmptyScriptPath.frame (h : EmptyScriptPath s out j bytes scratch) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, _, _, _, _, same, run, _, _, _, mem⟩ := h.path
  rw [mem, ← same]
  exact run.frame

/-- The count comparison after the sequence write adds no new effects. -/
theorem SequencePath.frame (h : SequencePath body s out j bytes x scratch) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, write, _, _, mem⟩ := h
  rw [mem]
  exact write.frame

/-- One complete record preserves the same disjoint reads as its
outpoint, empty script and sequence writes. -/
theorem OtherInput.frame {job : Fin 4 → Memory} (h : OtherInput body s out j bytes job) :
    InputFrame s.mem out.mem := by
  obtain ⟨_, _, _, _, _, point, empty, tail⟩ := h
  exact point.frame.trans (empty.frame.trans tail.frame)

/-- The full interval of unselected records preserves the same
disjoint reads, independently of its length. -/
theorem OtherInputs.frame (h : OtherInputs body i hash signature size work j s n out) :
    InputFrame s.mem out.mem := by
  obtain ⟨path⟩ := h
  induction path with
  | start => exact InputFrame.refl _
  | step _ _ _ last ih => exact ih.trans last.frame

/-- The two setup slots and all records before the script scan leave
the original caller unchanged outside the whole local signing span. -/
theorem SelectedPoint.frame (h : SelectedPoint body i coin input hash signature size s out work) :
    Scan.Framed s.mem out.mem (scratchAt compactLink) 4896 := by
  obtain ⟨_, _, _, _, _, _, head, steps, _, _, point, _, mem⟩ := h.path
  rw [mem]
  intro a k gap
  refine ((steps.frame.trans point.frame).span a k gap).trans ?_
  rw [head, loopFrame]
  exact ((gap.storeField 4200 8 (by decide)).read_store ..).trans
    ((gap.storeField 4240 8 (by decide)).read_store ..)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
