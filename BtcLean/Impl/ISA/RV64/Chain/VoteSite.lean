import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeGrow

/-!
  # The block index for btcd's soft fork state

  The chain looks up the parent of a block in its index. The lookup takes the lock of the
  index for reading and gives it back.

  Checked claims:
  * `VoteSite.more`: the index is still there when a part of the run has more inputs.
  * `free_same`: the lock stays free while its memory stays the same.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The chain at `b` has its index at `i`. The index has the nodes of the tree `T`. -/
structure VoteSite (G : Program) (S : Given) (V : IndexView) (T : Hash256 → List BlockHeader)
    (b i : Word) (f : List (BitVec 8) → Word) (n : Nat) : Prop where
  /-- The pointer to the index can be read. -/
  shown : Shown G.p.readable 8 (b + 160#64, 8)
  /-- No function changes it. -/
  own : Within S.I (b + 160#64, 8)
  /-- The pointer to the index. -/
  index : readLE S.start (b + 160#64) 8 = i
  /-- The number of readers can be written. -/
  lock : Owned G.p.readable G.p.writable 4 (i + 40#64, 4)
  /-- It is not on the stack. -/
  off : Off G (i + 40#64, 4)
  /-- The map of the index. -/
  nodes : IndexAt G V S i f n
  /-- The nodes of the index. -/
  tree : TreeAt G S f T

variable {G : Program} {S S' : Given} {V : IndexView} {T : Hash256 → List BlockHeader}
  {b i : Word} {f : List (BitVec 8) → Word} {n : Nat}

/-- More inputs keep the index. -/
theorem VoteSite.more (lib : IndexLibrary G V) (h : VoteSite G S V T b i f n) (e : Extends S S') :
    VoteSite G S' V T b i f n where
  shown := h.shown
  own := e.within h.own
  index := (e.read h.own).trans h.index
  lock := h.lock
  off := h.off
  nodes := by
    obtain ⟨ms, nodes, own⟩ := h.nodes.map
    refine ⟨h.nodes.shown, e.within h.nodes.own, ms, ?_, fun s mem => e.within (own s mem)⟩
    rw [e.read h.nodes.own]
    exact lib.nodes_same nodes fun s mem x hit => e.same x (own s mem x hit)
  tree := e.tree h.tree

/-- No function reads the index. -/
theorem free_same {m m' : Memory} (free : readLE m (i + 40#64) 4 = 0#64)
    (same : Same (i + 40#64, 4) m m') : readLE m' (i + 40#64) 4 = 0#64 :=
  (same.read .refl).trans free

end BtcLean.Impl.ISA.RV64.Chain
