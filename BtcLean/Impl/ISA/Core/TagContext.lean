import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.LegacyChecker
import BtcLean.Impl.ISA.Core.ShaAbsorb
import BtcLean.Impl.ISA.Core.ShaCopy

/-!
  # A global hash context of Bitcoin Core for a tag

  Before main starts, Core has absorbed the prefix of each Taproot tag in a
  global SHA-256 context. The loader puts the 104 bytes of such a context at
  a fixed address.

  Checked claims:
  * A memory that holds the segment has a context that has absorbed the prefix
    of the tag.
-/

namespace BtcLean.Impl.ISA.Core.TaprootLoader

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core.Bip341 (tagPrefix tagPrefix_length)
open BtcLean.Impl.ISA.Core.Sha (Buffered absorb reset reset_buffered)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {a : Word} {tag : String}

/-- A memory with the context at address zero. -/
def context (tag : String) : Memory := absorb (reset (fun _ => 0) 0) 0 (tagPrefix tag)

/-- The context at `a`. -/
def tagSegment (a : Word) (tag : String) : Segment := ⟨a, 104, fun j => context tag (word j)⟩

/-- The context has absorbed the prefix. -/
theorem tagSegment_buffered (h : ∀ j < 104, m (a + word j) = (tagSegment a tag).byte j) :
    Buffered m a (tagPrefix tag) := by
  have first : Buffered (context tag) 0 (tagPrefix tag) :=
    (reset_buffered _ _).absorb (by rw [tagPrefix_length]; decide)
  refine first.moved (List.ofFn_inj.mpr (funext fun j => ?_))
  refine congrArg UInt8.ofBitVec ((h j j.isLt).trans ?_)
  exact congrArg (context tag) (BitVec.zero_add _).symm

end BtcLean.Impl.ISA.Core.TaprootLoader
