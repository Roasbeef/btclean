import BtcLean.Impl.ISA.Spend.TxSubset
import Mathlib.Data.List.Sort

/-!
  # Installing witness checks beside the P2PKH signature verifier

  The two targets have separate images for the witness methods.
  Order those extra segments together with each original verifier.
  The caller still uses the same input slot and script addresses.

  Checked claims:
  * All three original mappings remain installed when the combined
    layout is installed and their ordered segment lists fit.
-/

namespace BtcLean.Impl.ISA.Spend.SplitFixture

open BtcLean.Impl.Btcd.RiscV (Memory)
open RV64.EngineWitness (Segment)

/-- The supplied methods and the verifier keep their linked addresses. -/
def extend (helpers verifier : List Segment) : List Segment :=
  List.insertionSort (fun a b => a.start.toNat ≤ b.start.toNat) (helpers ++ verifier)

/-- An extended verifier image supplies its original segments, its
digest helpers and the entire two-script witness caller. -/
theorem installed_extend {m : Memory} {i count : Nat} {sig pk : List UInt8}
    {helpers verifier digest witness : List Segment}
    (ok : Segment.Installed m (parts i count sig pk (extend helpers verifier)))
    (orderedVerifier : Segment.ordered 0 (parts i count sig pk verifier) = true)
    (orderedDigest : Segment.ordered 0 (parts i count sig pk digest) = true)
    (orderedWitness : Segment.ordered 0 (parts i count sig pk witness) = true)
    (base : digest ⊆ verifier) (extra : witness.Sublist (extend helpers digest)) :
    Segment.Installed m (parts i count sig pk verifier) ∧
    Segment.Installed m (parts i count sig pk digest) ∧
    Segment.Installed m (parts i count sig pk witness) := by
  have original : verifier ⊆ extend helpers verifier := by
    intro seg mem
    rw [extend, List.mem_insertionSort]
    exact List.mem_append_right _ mem
  have includes : witness ⊆ extend helpers verifier := by
    intro seg mem
    have included := extra.subset mem
    rw [extend, List.mem_insertionSort, List.mem_append] at included ⊢
    exact included.imp_right (fun present => base present)
  have full := ok.subset orderedVerifier (parts_subset original)
  exact ⟨full, full.subset orderedDigest (parts_subset base),
    ok.subset orderedWitness (parts_subset includes)⟩

end BtcLean.Impl.ISA.Spend.SplitFixture
