import BtcLean.Impl.ISA.RV64.VerifyKeyHashCopyReads
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyCopied

/-!
  # The vector ends after copying the digest

  Checked claims:
  * The caller sees the reduced stack and the exact source end.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)

set_option maxRecDepth 65536

open Core.SequencePool (reader)
variable {signature key : List UInt8} {ptr address array fresh : Word} {u : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable {n : Nat}

variable {base : Word}
open VerifySequenceFixture (live)

/-- The private index change preserves every reserved byte.
The copy retains the stack end and third header. -/
theorem EmptyCopied.kept (run : EmptyCopied ptr address array fresh signature key out u) :
    array = headers 4 ∧ fresh = 0 ∧
    Tokenizer.Keeps (retained ptr address array signature key)
      (reserved (cleared (popped out.mem array) array)) u.mem := by
  obtain ⟨b, call, alloc, _, _, effect, _, _, _, _, _, _, _, keptBytes, _⟩ := run
  obtain ⟨arr, slot, pop, request, _, _, _, _, _, _, _, _, _, _, abi, _, _, _, _, _, _, _,
    memBefore, _⟩ := alloc
  have eq := abi.2.2
  have preserved : Tokenizer.Keeps (retained ptr address array signature key)
      (cleared (popped out.mem array) array) b.mem := by
    rw [← memBefore]
    exact eq
  rw [effect] at keptBytes
  refine ⟨arr, slot, ?_⟩
  intro x held
  apply (keptBytes x held).trans
  simp only [reserved, store64, storeLE, preserved x held]

/-- The callee leaves each live read outside the end word
and the vacant header equal to its value before the pop. -/
theorem EmptyCopied.read (run : EmptyCopied ptr address array fresh signature key out u)
    (held : Span (retained ptr address array signature key) base n)
    (endPtr : DisjointRead (sp + 64) 8 base n)
    (gap : DisjointRead (headers 4 + 48) 24 base n) :
    readLE u.mem base n = readLE out.mem base n := by
  obtain ⟨rfl, _, same⟩ := run.kept
  rw [same.read held, reservedFrame _ _ gap, clearedFrame _ _ gap, poppedFrame _ _ endPtr]

/-- Executable regions in low memory survive preparation and
the copy. Neither header write may overlap the selected region. -/
theorem EmptyCopied.mapped {image : Array (BitVec 8)}
    (run : EmptyCopied ptr address array fresh signature key out u)
    (held : Span live base image.size)
    (endPtr : DisjointRead (sp + 64) 8 base image.size)
    (gap : DisjointRead (headers 4 + 48) 24 base image.size)
    (mapped : Text.Mapped base image out.mem) : Text.Mapped base image u.mem := by
  obtain ⟨rfl, _, same⟩ := run.kept
  exact same.mapped (keepLow held) (reservedFrame.mapped gap
    (clearedFrame.mapped gap (poppedFrame.mapped endPtr mapped)))

/-- After the bulk copy the stack end still points at the
third header and the local allocation retains its true limit. -/
theorem EmptyCopied.vectorEnds (run : EmptyCopied ptr address array fresh signature key out u)
    (done : VectorHashed signature key ptr address array fresh out) :
    readLE u.mem (sp + 64) 8 = headers 4 + 48 ∧
    readLE u.mem (child sp + 832) 8 = reader 20 + 20 := by
  obtain ⟨rfl, _, same⟩ := run.kept
  have gap : DisjointRead (headers 4 + 48) 24 (sp + 64) 8 := away (by decide)
  constructor
  · rw [same.read (keepLow (VerifySequenceFixture.kept (a := sp + 64) (n := 8) (by decide))),
      reservedFrame _ _ gap, clearedFrame _ _ gap]
    exact readLE_store64 ..
  rw [run.read (keepLow (VerifySequenceFixture.kept (a := child sp + 832) (n := 8) (by decide)))
    (away (by decide)) (away (by decide))]
  exact done.2.2.1.1.2.2

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
