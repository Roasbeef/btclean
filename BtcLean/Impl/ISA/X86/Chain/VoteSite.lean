import BtcLean.Impl.ISA.RV64.Chain.VoteSite
import BtcLean.Impl.ISA.X86.Chain.Go.IndexLibrary

/-!
  # The index of the block chain stays when a function gets more inputs

  The index is described as for RISC-V, over the data of the x86-64 program.

  Checked claims: none. This module moves the description to a larger set of inputs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (Given IndexView Extends)
open BtcLean.Impl.ISA.RV64.Chain (VoteSite)
open BtcLean.Impl.ISA.Symbolic BtcLean.Consensus
open Wide Go

variable {G : Program} {S S' : Given} {V : IndexView} {T : Hash256 → List BlockHeader}
  {b i : Word} {f : List (BitVec 8) → Word} {n : Nat}

/-- More inputs keep the index. -/
theorem voteSite_more (lib : IndexLibrary G V) (h : VoteSite G.base S V T b i f n)
    (e : Extends S S') : VoteSite G.base S' V T b i f n where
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

end BtcLean.Impl.ISA.X86.Chain
