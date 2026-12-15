import BtcLean.Impl.ISA.X86.VerifyUnlockFindReadArea

/-!
  # The child reader frame and the retained result

  The link and saved registers lie below the parent. The opcode and
  iterator occupy exactly 12 more bytes ending where the result
  begins. The spilled result length lies outside both ranges.

  Checked claims:
  * These two ranges cover every possible reader store.
  * The surviving reads recover the caller, inputs and actual prefix.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat} {data : Word}

variable {i : Nat}

open BtcLean.Impl.ISA.TokenizerImages

/-- The null reader and its caller change at most 96 bytes below
the parent and 12 bytes for the opcode and cursor. -/
def FindReadFrame (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead findScratch 96 a k → DisjointRead (findSP + 68) 12 a k →
    readLE heap a k = readLE m a k

/-- The pushed link and the child's preserved reads jointly give the
two-region frame for the linked call and return. -/
theorem FindReadFrame.ofPreserved
    (kept : findArea.Preserved 88 (storeLE 8 m (findSP - 8) link) heap) :
    FindReadFrame m heap := by
  intro a k low hi
  exact (kept a k ⟨low.storeField 0 88 (by decide), hi.storeField 4 8 (by decide),
    hi.storeField 0 4 (by decide)⟩).trans ((low.storeField 88 8 (by decide)).read_store _ _)

/-- The reader effects fit inside the overall helper frame. -/
theorem FindReadFrame.reads (frame : FindReadFrame m heap) : FindReads m heap :=
  fun a k lo hi => frame a k (lo.storeField 0 96 (by decide)) (hi.storeField 44 12 (by decide))

/-- Only the cursor may change among the saved local values. In
particular the child's two outputs leave all retained bytes intact. -/
theorem FindReadFrame.locals (frame : FindReadFrame m heap)
    (prior : FindLocals m cursor bytes) (room : bytes.length ≤ 25) :
    FindLocals heap (readLE heap (findSP + 72) 8) bytes := by
  have wide : Scan.Framed m heap findScratch 176 :=
    fun a k gap => frame a k (gap.storeField 0 96 (by decide))
      (gap.storeField 164 12 (by decide))
  unfold FindReadFrame at frame
  refine ⟨rfl, ?_, ?_, ?_, prior.output.after ?_⟩
  · simpa (disch := apply separate <;> decide) only [frame] using prior.storage
  · simpa (disch := apply separate <;> decide) only [frame] using prior.spill
  · simpa (disch := apply separate <;> decide) only [frame] using prior.count
  intro j hj
  exact wide.byte (n := 25) (separate (by decide) (by decide) (by decide))
    (show j < 25 by omega)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
