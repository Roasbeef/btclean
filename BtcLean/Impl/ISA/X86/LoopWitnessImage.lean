import BtcLean.Impl.ISA.X86.LoopImageSteady
import BtcLean.Impl.ISA.X86.SegwitGiven

/-!
  # The code of the witness signature hash in btcd's script loop on x86-64

  In the script of a version-zero witness program the signature opcodes use the
  BIP143 signature hash. The loop then enters more functions of btcd than under
  the legacy rules. This lists their code and their constants.

  Checked claims:
  * The image is still loaded in every memory with the same inputs, and more
    inputs do no harm.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The functions that only the witness rules use. -/
def witnessCodes : List (Word × Array (BitVec 8)) :=
  SegwitHash.texts ++ HashDriver.texts ++ OpCheckSig.witnessTexts

/-- The code and the constants of the witness signature hash are loaded. They
are inputs. -/
structure WitnessImage (p : Permissions) (I : Word → Prop) (m : Memory) : Prop where
  /-- The functions. -/
  codes : ∀ t ∈ witnessCodes, Linked p I m t
  /-- The constants of DoubleHashRaw. -/
  tables : ∀ t ∈ HashDriver.constants, Constant p I m t
  /-- The type descriptors. -/
  types : ∀ k : GoType, Constant p I m (k.base, k.image)

variable {p : Permissions} {I J : Word → Prop} {m heap : Memory}

/-- The image depends only on the inputs, and more inputs do no harm. -/
theorem WitnessImage.steady (h : WitnessImage p I m) (same : ∀ x, I x → J x ∧ heap x = m x) :
    WitnessImage p J heap where
  codes t mem := (h.codes t mem).steady same
  tables t mem := (h.tables t mem).steady same
  types k := (h.types k).steady same

end BtcLean.Impl.ISA.X86.Loop
