import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.LegacyChecker
import BtcLean.Impl.ISA.Core.ShaAbsorb
import BtcLean.Impl.ISA.Core.ShaCopy

/-!
  # A global hash context of Bitcoin Core for a tag

  Before main starts, Core has absorbed the prefix of each Taproot tag in a
  global SHA-256 context. The loader puts the 104 bytes of such a context at
  a fixed address.

  The same segment serves any other global context, such as those of the
  signature cache.

  Checked claims:
  * A memory that holds the segment has a context that has absorbed its bytes.
  * For a tag, these bytes are the prefix of the tag.
-/

namespace BtcLean.Impl.ISA.Core.TaprootLoader

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core.Bip341 (tagPrefix tagPrefix_length)
open BtcLean.Impl.ISA.Core.Sha (Buffered absorb reset reset_buffered)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {a : Word} {tag : String} {bytes : List UInt8}

/-- A memory with a context at address zero that has absorbed `bytes`. -/
def context (bytes : List UInt8) : Memory := absorb (reset (fun _ => 0) 0) 0 bytes

/-- The context at `a`. -/
def contextSegment (a : Word) (bytes : List UInt8) : Segment :=
  ⟨a, 104, fun j => context bytes (word j)⟩

/-- The context at `a` for a tag. -/
def tagSegment (a : Word) (tag : String) : Segment := contextSegment a (tagPrefix tag)

/-- The context has absorbed the bytes. -/
theorem contextSegment_buffered (small : bytes.length < 2 ^ 64)
    (h : ∀ j < 104, m (a + word j) = (contextSegment a bytes).byte j) : Buffered m a bytes := by
  have first : Buffered (context bytes) 0 bytes :=
    (reset_buffered _ _).absorb (by simpa using small)
  refine first.moved (List.ofFn_inj.mpr (funext fun j => ?_))
  refine congrArg UInt8.ofBitVec ((h j j.isLt).trans ?_)
  exact congrArg (context bytes) (BitVec.zero_add _).symm

/-- The context for a tag has absorbed the prefix. -/
theorem tagSegment_buffered (h : ∀ j < 104, m (a + word j) = (tagSegment a tag).byte j) :
    Buffered m a (tagPrefix tag) :=
  contextSegment_buffered (by rw [tagPrefix_length]; decide) h

end BtcLean.Impl.ISA.Core.TaprootLoader
