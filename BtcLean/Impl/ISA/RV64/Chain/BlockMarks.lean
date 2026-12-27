import BtcLean.Impl.ISA.RV64.Chain.BlockTree
import BtcLean.Impl.ISA.RV64.Chain.Marked

/-!
  # The block index behind btcd's connectBestChain

  Checked claims:
  * `BlockTree.marked`: new bits for blocks in the database keep the rules of the index.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {C : CoinView} {S : Given} {ks : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {f : List (BitVec 8) → Word}
  {T : Hash256 → List BlockHeader} {W W' : Word → Word} {y : Word} {bs : List BtcLean.Block}

/-- New bits for the nodes of a chain keep the rules of the index. -/
theorem BlockTree.marked (tree : BlockTree G C S ks stored f T W)
    (known : KnownAt G C S ks stored (f (hashKey (firstHash C))) y bs)
    (marks : Marked S y bs.length W W') : BlockTree G C S ks stored f T W' :=
  { tree with
    data := fun K some => by
      rw [← tree.data K some]
      rcases marks (f (hashKey K)) with eq | ⟨-, eq⟩ <;> rw [eq]
    plain := fun K some none => by
      rcases marks (f (hashKey K)) with eq | ⟨⟨j, le, eq⟩, -⟩
      · rw [eq]
        exact tree.plain K some none
      · exact absurd none (tree.stored_head some (eq ▸ known.drop le)) }

end BtcLean.Impl.ISA.RV64.Chain
