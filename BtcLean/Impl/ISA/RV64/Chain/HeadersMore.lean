import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.TreeGrow
import BtcLean.Impl.ISA.RV64.Chain.HeadersAt

/-!
  # Inputs and nodes for the header chain in memory

  Checked claims:
  * `HeadersAt.more`: the state is one with more inputs.
  * `HeadersAt.same`: writes elsewhere keep the state.
  * `HeadersAt.nodes_at`: the nodes that the database does not have yet are the
    last blocks of chains.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go

variable {G : Program} {V : IndexView} {P : HeaderChainParams} {S S' : Given} {m : Memory}
  {i v : Word} {s : HeaderStore} {T : Hash256 → List BlockHeader} {H : Hash256}

/-- The state with more inputs. -/
theorem HeadersAt.more (h : HeadersAt G V P S m i v s T H) (e : Extends S S') :
    HeadersAt G V P S' m i v s T H :=
  { h with
    pointer := e.within h.pointer
    nodes := by rw [e.read h.pointer]; exact h.nodes
    tree := e.tree h.tree
    view := e.viewIn h.view }

/-- Writes elsewhere keep the state. -/
theorem HeadersAt.same {m' : Memory} (h : HeadersAt G V P S m i v s T H) (lib : IndexLibrary G V)
    (one : Same (i + 24#64, 24) m m') (two : Same (i + 56#64, 8) m m') (three : Same (v, 32) m m')
    (four : ∀ r ∈ s.ranges, Same r m m') : HeadersAt G V P S m' i v s T H :=
  { h with
    lock := h.lock.same one
    free := (three.read (by region)).trans h.free
    nodes := lib.nodes_same h.nodes fun r mem => four r (.tail _ (List.mem_append_left _ mem))
    marks := by
      rw [two.read .refl]
      exact lib.marks_same h.marks fun r mem => four r (.tail _ (List.mem_append_right _ mem))
    view := h.view.same
      (fun x hit => three x (Part.at_ 8#64 24 (by dsimp only; decide) x hit)) (four _ (.head _)) }

/-- The new nodes are the last blocks of chains. -/
theorem HeadersAt.nodes_at (h : HeadersAt G V P S m i v s T H) :
    ∀ x ∈ s.dirty, Within S.I (x + 112#64, 1) ∧ ∃ h l, ChainAt G S x (h :: l) := by
  intro x mem
  obtain ⟨K, some, rfl⟩ := h.dirty x mem
  obtain ⟨y, l, eq⟩ := List.exists_cons_of_ne_nil some
  exact ⟨h.tree.status K some, y, l, eq ▸ h.tree.chain K⟩

end BtcLean.Impl.ISA.RV64.Chain
