import BtcLean.Impl.ISA.RV64.VerifyKeyHashStore

/-!
  # Live reads across the RV64 bulk copy

  Keep the two overwritten regions explicit, so a later
  read of the stack end uses the pop's value.

  Checked claims:
  * Protected fields and executable regions outside both stores survive.
  * The caller sees the shortened stack and the original vector capacity.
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

variable {base : Word} {n : Nat}

/-- All original low memory remains protected during memmove. -/
theorem keepLow (h : Span live base n) :
    Span (retained ptr address array signature key) base n :=
  protectSpan (h.mono fun _ h => .inl h)

/-- The only writes before the copy were the stack end and
the third header, and the response retains these two stores. -/
theorem Copied.kept (run : Copied ptr address array fresh signature key out u) :
    array = headers 4 ∧ fresh = payload 2 ∧
    Tokenizer.Keeps (retained ptr address array signature key)
      (reserved (cleared (popped out.mem array) array)) u.mem := by
  obtain ⟨_, _, alloc, _, _, effect, _, _, _, _, _, _, _, keptBytes, _⟩ := run
  obtain ⟨arr, slot, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mem, _⟩ := alloc
  rw [effect, mem] at keptBytes
  exact ⟨arr, slot, keptBytes⟩

/-- The callee leaves each live read outside the end word
and the vacant header equal to its value before the pop. -/
theorem Copied.read (run : Copied ptr address array fresh signature key out u)
    (held : Span (retained ptr address array signature key) base n)
    (endPtr : DisjointRead (sp + 64) 8 base n)
    (gap : DisjointRead (headers 4 + 48) 24 base n) :
    readLE u.mem base n = readLE out.mem base n := by
  obtain ⟨rfl, _, same⟩ := run.kept
  rw [same.read held, reservedFrame _ _ gap, clearedFrame _ _ gap, poppedFrame _ _ endPtr]

/-- Executable regions in low memory survive preparation and
the copy. Neither header write may overlap the selected region. -/
theorem Copied.mapped {image : Array (BitVec 8)}
    (run : Copied ptr address array fresh signature key out u)
    (held : Span live base image.size)
    (endPtr : DisjointRead (sp + 64) 8 base image.size)
    (gap : DisjointRead (headers 4 + 48) 24 base image.size)
    (mapped : Text.Mapped base image out.mem) : Text.Mapped base image u.mem := by
  obtain ⟨rfl, _, same⟩ := run.kept
  exact same.mapped (keepLow held) (reservedFrame.mapped gap
    (clearedFrame.mapped gap (poppedFrame.mapped endPtr mapped)))

/-- After the bulk copy the stack end still points at the
third header and the local allocation retains its true limit. -/
theorem Copied.ends (run : Copied ptr address array fresh signature key out u)
    (done : Hashed signature key ptr address array fresh out) :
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
