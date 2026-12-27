import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Inside
import BtcLean.Impl.ISA.RV64.Chain.IndexRenewed

/-!
  # The memory in the loop that marks entries in `AcceptBlockHeader` of Core on RV64

  Checked claims:
  * `Marked.less`: the number of requests has an upper bound.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The memory that the loop changes: the status of each entry and the set of changed
entries. -/
def markParts (I : HeaderIndex) (c : Word) : List (Word × Nat) :=
  (I.nodes.map fun y => (y + 128#64, 4)) ++ setParts (c + 2176#64) I.changed.list

/-- The memory in the loop. The index has another set of changed entries, and the state is
fresh. -/
structure Marked (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell c : Word)
    (I : HeaderIndex) (x : BlockHeader) (R : List (Word × Nat)) (d : Nat) (r : Nat → Word)
    (m heap : Memory) : Prop where
  /-- The frame and the block hash. -/
  now : Inside p lib H cell x R d [] r m heap
  /-- The index. -/
  index : ∃ t key, HeaderIndexAt p H c (I.withChanged t key) heap ∧
    ∀ s ∈ setParts (c + 2176#64) t.list,
      s ∈ setParts (c + 2176#64) I.changed.list ∨ Unused H m s
  /-- The state. -/
  fresh : FreshState p H (r 12) heap

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {I : HeaderIndex} {x : BlockHeader}
  {cell c : Word} {R : List (Word × Nat)} {d e : Nat} {r : Nat → Word} {m heap : Memory}

/-- A larger number of requests. -/
theorem Marked.less (h : Marked p lib H cell c I x R d r m heap) (le : d ≤ e) :
    Marked p lib H cell c I x R e r m heap := ⟨h.now.less le, h.index, h.fresh⟩

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
