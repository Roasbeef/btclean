import Shrincs.NodeRow
import Shrincs.HasherRep

/-!
  # The worker contract for SHRINCS leaf calculations

  Each invocation of the callback receives a fresh or reused hasher with
  the expected prefix, plus the resources for a single index. The caller
  must split shared inputs and any output buffers before the call. This
  prevents two callbacks from assuming exclusive access to the same bytes.

  `wpParLeaves` in `ParLeaves.lean` proves this contract for the translated
  worker pool. The caller supplies the callback and its proof for one slot.
-/

namespace Perennial
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open TxscriptCrypto (ofU8)
open TxscriptHash.S256Go
open github_com.btcsuite.btcd.shrincs
namespace ShrincsGo

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The worker pool runs the callback once per slot and waits for all the
results. The callback contract specifies the indexed reads and writes. -/
def ParLeavesContract (marshaled : List w8 → List w8 → Prop) : Prop :=
  ∀ (pk : Loc) (pkSeed : List UInt8) (dk : DFrac) (count : w64) (m : Nat) (leaf : GoFunc)
      (R S : Nat → IProp GF) (N : Nat → List UInt8),
    sint.Z count = (m : Int) → pkSeed.length = 16 → m ≤ 2 ^ 32 →
    {{ (sha256Pkg ∗ pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ([∗list] i ∈ List.range m, R i) ∗
        (□ ∀ (t : Loc) (x : w64) (_ : 0 ≤ sint.Z x ∧ sint.Z x < m) (Ψ : val → IProp GF),
          hasherRep marshaled t pkSeed -∗ R (sint.Z x).toNat -∗
          (hasherRep marshaled t pkSeed -∗ S (sint.Z x).toNat -∗
            Ψ #(array.mk 16 (ofU8 (N (sint.Z x).toNat)) : GoArray w8 16)) -∗
          WP (App (App (Val #leaf) (Val #t)) (Val #x)) {{ Ψ }}) : IProp GF) }}
      (App (App (App (Val (@! parLeaves)) (Val #pk)) (Val #count)) (Val #leaf))
    {{ (xs : GoSlice), RET #xs; pk ↦{dk} (array.mk 16 (ofU8 pkSeed) : GoArray w8 16) ∗
        ([∗list] i ∈ List.range m, S i) ∗ xs ↦* nodeRow m N }}

end ShrincsGo
end Perennial
