import Mathlib.Data.List.InsertIdx
import BtcLean.Impl.ISA.X86.EngineWitnessBothScripts
import BtcLean.Impl.ISA.Spend.TxSubset

/-!
  # The linked x86-64 string helper beside the btcd constructor

  The caller installs the extra text in address order. The same
  selected transaction input and both script fields still supply
  the original entry layout.

  Checked claims:
  * The error helper fits between the existing linked images.
  * Loading the extended images retains the selected witness count
    and the original constructor and parser setup.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.Malformed

open BtcLean.Impl.Btcd.RiscV (Memory)
open TokenizerImages Spend
open RV64.EngineWitness (Segment)

set_option maxRecDepth 65536

/-- The linked concatenation helper in address order. -/
def images : List Segment :=
  SequenceWit.images.insertIdx 2 (.image btcdAMD64ConcatString4Base btcdAMD64ConcatString4)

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
    WitnessCaller m i count n sig pk SequenceWit.images := by
  have incl : SequenceWit.images ⊆ images :=
    List.subset_insertIdx ..
  exact ⟨caller.1.subset (SplitFixture.ordered valid fit sigOk pkOk (by decide +kernel))
    (SplitFixture.parts_subset incl), caller.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.Malformed
