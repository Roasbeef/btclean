import BtcLean.Impl.ISA.X86.EngineWitnessBothUnexpected
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierLayout
import BtcLean.Impl.ISA.Spend.ConstructorLayout

/-!
  # The x86-64 signing caller with both witness helpers

  NewEngine may consult buildWitnessProgram before Execute can use
  the signature verifier. Install both methods alongside the original
  signing images without moving either script or the transaction.

  Checked claims:
  * Both callers use their original linked code in the same memory.
  * All segments are disjoint from the scripts and the pointer table.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open RV64.EngineWitness (Segment)
open SpendImages Spend

set_option maxRecDepth 65536

/-- The two additional witness methods occupy their file-backed addresses. -/
def witnessText : List Segment :=
  [.image btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram,
   .image btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram]

/-- The signature and witness helpers share an address-ordered mapping. -/
def segments : List Segment :=
  SplitFixture.extend witnessText KeyHash.verifierSegments

/-- All combined images fit between the script storage and the first input slot. -/
theorem fits : Segment.ordered 0xf000 (segments ++ [.field 0x1000000 0x4000]) = true := by
  decide +kernel

private theorem digest : DigestLayout.images ⊆ KeyHash.verifierSegments := by
  intro seg mem
  rw [KeyHash.verifierSegments, List.mem_insertionSort]
  rw [List.mem_append]
  exact .inl (List.mem_append_right _ mem)

private theorem includes :
    SequenceWit.images.Sublist (SplitFixture.extend witnessText DigestLayout.images) := by
  repeat' first
    | exact List.Sublist.slnil
    | apply List.Sublist.cons_cons
    | apply List.Sublist.cons

variable {m : Memory} {i count : Nat} {sig pk : List UInt8}

/-- The installed bytes contain the original verifier mapping, the
ordinary digest layout and all constructor images, on the same scripts. -/
theorem installed (valid : i < count) (fit : count ≤ 2 ^ 21)
    (small : sig.length ≤ 10000) (short : pk.length ≤ 10000)
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk segments)) :
    Segment.Installed m (SplitFixture.parts i count sig pk KeyHash.verifierSegments) ∧
    Segment.Installed m (DigestLayout.parts i count sig pk) ∧
    Segment.Installed m (SplitFixture.parts i count sig pk SequenceWit.images) :=
  SplitFixture.installed_extend ok
    (SplitFixture.ordered valid fit small short KeyHash.verifierFits)
    (DigestLayout.ordered valid fit small short)
    (SplitFixture.ordered valid fit small short (by decide +kernel)) digest includes

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
