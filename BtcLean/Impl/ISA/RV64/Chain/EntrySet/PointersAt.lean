import BtcLean.Impl.ISA.RV64.Chain.EntrySet.NodesAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary

/-!
  # A set of index entries in memory

  A `std::set<CBlockIndex*>` has the addresses of index entries in its nodes. The set is in the
  order of these addresses.

  Checked claims:
  * `PointersAt.since`: the set survives a step that changes other memory in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The set with the header `h`. Its nodes form the tree `t` and hold the addresses `key`. -/
structure PointersAt (p : Permissions) {ok : Word → Prop} (H : Heap ok) (h : Word) (t : Shape)
    (key : Word → Word) (m : Memory) : Prop extends NodesAt p H h t key m where
  /-- The addresses are in order. -/
  sorted : t.list.Pairwise fun x y => (key x).toNat < (key y).toNat

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h : Word} {t : Shape}
  {key : Word → Word} {m heap : Memory}

/-- The set survives a step that changes or returns other memory in use. -/
theorem PointersAt.across {gone S : List (Word × Nat)} {c : Nat} (s : PointersAt p H h t key m)
    (step : Since H gone S c m heap) (some : ∀ q ∈ gone, 0 < q.2)
    (gap : ∀ q ∈ gone ++ S, ∀ s ∈ setParts h t.list, Apart q s) : PointersAt p H h t key heap :=
  ⟨s.toNodesAt.across step some gap, s.sorted⟩

/-- The set survives a step that changes other memory in use. -/
theorem PointersAt.since {S : List (Word × Nat)} {c : Nat} (s : PointersAt p H h t key m)
    (step : Since H [] S c m heap) (gap : ∀ q ∈ S, ∀ s ∈ setParts h t.list, Apart q s) :
    PointersAt p H h t key heap := s.across step (by simp) gap

end BtcLean.Impl.ISA.RV64.Chain
