import BtcLean.Impl.ISA.X86.EngineMalformedMemory
import BtcLean.Impl.ISA.X86.EnginePushRejected

/-!
  # The linked x86-64 push-only scanner in the witness caller

  A P2SH spend enters the scanner before the normal parser loop.
  The scanner uses the same tokenizer and error helpers.

  Checked claims:
  * The linked scanner fits between the existing, disjoint images.
  * Installing it preserves both scripts, the caller and all parser images.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Candidate

open BtcLean.Impl.Btcd.RiscV (Memory)
open TokenizerImages Spend SpendImages
open RV64.EngineWitness (Segment)

set_option maxRecDepth 65536

/-- The constructor, parser, scanner and error support in address order. -/
def images : List Segment :=
  Malformed.images.insertIdx 13 (.image btcdAMD64PushOnlyBase btcdAMD64PushOnly)

/-- The caller has room for the additional text before the input array. -/
theorem ordered : Segment.ordered 0xf000 (images ++ [.field 0x1000000 0x4000]) = true := by
  decide +kernel

/-- Loading the two scripts and the extended image list over the
selected witness field and any original caller memory. -/
def memory (raw : Memory) (i count n : Nat) (sig pk : List UInt8) : Memory :=
  Segment.loadWith (Segment.loadWith raw [.field 0x4048 (Tokenizer.word n)])
    (SplitFixture.parts i count sig pk images)

variable {i count n : Nat} {sig pk : List UInt8} {m : Memory}

/-- Both scripts, the witness length and all parser images are present
in the caller memory for every selected slot. -/
theorem installed (raw : Memory) (valid : i < count) (fit : count ≤ 2 ^ 21)
    (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000) (n : Nat) :
    WitnessCaller (memory raw i count n sig pk) i count n sig pk images :=
  WitnessCaller.place valid fit sigOk pkOk ordered n raw

/-- The new images retain the original selected caller. -/
theorem original (valid : i < count) (fit : count ≤ 2 ^ 21)
    (sigOk : sig.length ≤ 10000) (pkOk : pk.length ≤ 10000)
    (caller : WitnessCaller m i count n sig pk images) :
    WitnessCaller m i count n sig pk Malformed.images := by
  have incl : Malformed.images ⊆ images :=
    List.subset_insertIdx ..
  exact ⟨caller.1.subset (SplitFixture.ordered valid fit sigOk pkOk Malformed.ordered)
    (SplitFixture.parts_subset incl), caller.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Candidate
