import BtcLean.Impl.ISA.RV64.Chain.EntrySet.PointersAt
import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainPlace
import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainView
import BtcLean.Impl.ISA.RV64.Chain.MostWork.TreeEntryAt
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipSearch

/-!
  # The memory for the choice of the best chain in Core on RV64

  Checked claims:
  * `SelectionAt.below`, `SelectionAt.beside`: the stack and the ranges that may change are apart
    from each other.
  * `SelectionAt.search`: a function can search a known entry in the set of candidates.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The ranges of the memory: the stack, the four pointers in the `Chainstate`, the active chain,
the pointer to the best failed entry, the set of candidates, the set of changed entries, and the
entries. -/
def selectionParts (S : Word × Nat) (K : ChainPlace) (V : ChainView) : List (Word × Nat) :=
  S :: (K.state + 72#64, 32) :: (V.array, 8 * V.active.length) :: (K.chainman + 24#64, 8) ::
    (setParts (K.state + 160#64) V.tips.list ++
      (setParts (K.manager + 128#64) V.changed.list ++ K.known.map (·, 152)))

/-- The memory for the choice of the best chain. -/
structure SelectionAt (p : Permissions) {ok : Word → Prop} (H : Heap ok) (S : Word × Nat)
    (K : ChainPlace) (V : ChainView) (m : Memory) : Prop where
  /-- The set of candidates. -/
  tips : NodesAt p H (K.state + 160#64) V.tips V.key m
  /-- It is in the order of work, arrival and address. -/
  sorted : V.tips.list.Pairwise fun x y => K.tree.ranks.Less (V.key x) (V.key y)
  /-- The number of candidates. -/
  count : readLE m (K.state + 192#64) 8 = BitVec.ofNat 64 V.tips.list.length
  /-- The candidates are known entries. -/
  known : ∀ x ∈ V.tips.list, V.key x ∈ K.known
  /-- The set of changed entries. -/
  changed : PointersAt p H (K.manager + 128#64) V.changed V.changedKey m
  /-- The entries. -/
  entries : ∀ e ∈ K.known, TreeEntryAt p K.tree (V.status e) e m
  /-- The program may read the pointers in the `Chainstate`. -/
  fields : Shown p.readable 8 (K.state + 72#64, 32)
  /-- The `BlockManager`. -/
  manager : readLE m (K.state + 72#64) 8 = K.manager
  /-- The `ChainstateManager`. -/
  chainman : readLE m (K.state + 80#64) 8 = K.chainman
  /-- The start of the active chain. -/
  first : readLE m (K.state + 88#64) 8 = V.array
  /-- Its end. -/
  last : readLE m (K.state + 96#64) 8 = V.array + BitVec.ofNat 64 (8 * V.active.length)
  /-- The active chain is not longer than the largest height. -/
  short : V.active.length < 2 ^ 31
  /-- The program may read the active chain. -/
  array : Shown p.readable 8 (V.array, 8 * V.active.length)
  /-- The entries of the active chain. -/
  items : ∀ i e, V.active[i]? = some e →
    readLE m (V.array + BitVec.ofNat 64 (8 * i)) 8 = e
  /-- The program may write the pointer to the best failed entry. -/
  slot : Owned p.readable p.writable 8 (K.chainman + 24#64, 8)
  /-- The best failed entry. -/
  worst : readLE m (K.chainman + 24#64) 8 = V.worst
  /-- The program may read its work. -/
  worstAt : V.worst ≠ 0#64 →
    Shown p.readable 4 (V.worst + 40#64, 32) ∧ Apart S (V.worst + 40#64, 32)
  /-- All ranges are in use. -/
  used : ∀ q ∈ selectionParts S K V, H.Owned m q.1 q.2
  /-- They do not overlap. -/
  apart : (selectionParts S K V).Pairwise Apart

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {S Q : Word × Nat} {K : ChainPlace}
  {V : ChainView} {a k : Word} {m : Memory}

/-- The stack is apart from the other ranges. -/
theorem SelectionAt.below (h : SelectionAt p H S K V m) :
    Apart S (K.state + 72#64, 32) ∧ Apart S (V.array, 8 * V.active.length) ∧
      Apart S (K.chainman + 24#64, 8) ∧
        (∀ q ∈ setParts (K.state + 160#64) V.tips.list, Apart S q) ∧
          (∀ q ∈ setParts (K.manager + 128#64) V.changed.list, Apart S q) ∧
            ∀ e ∈ K.known, Apart S (e, 152) := by
  have := (List.pairwise_cons.mp h.apart).1
  simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map] at this
  exact this

/-- So are the ranges that may change. -/
theorem SelectionAt.beside (h : SelectionAt p H S K V m) :
    (∀ q ∈ setParts (K.state + 160#64) V.tips.list, Apart (K.chainman + 24#64, 8) q) ∧
      (∀ q ∈ setParts (K.manager + 128#64) V.changed.list, Apart (K.chainman + 24#64, 8) q) ∧
        (∀ e ∈ K.known, Apart (K.chainman + 24#64, 8) (e, 152)) ∧
          (∀ q ∈ setParts (K.state + 160#64) V.tips.list,
            (∀ r ∈ setParts (K.manager + 128#64) V.changed.list, Apart q r) ∧
              ∀ e ∈ K.known, Apart q (e, 152)) ∧
            (∀ q ∈ setParts (K.manager + 128#64) V.changed.list, ∀ e ∈ K.known,
              Apart q (e, 152)) ∧ K.known.Pairwise fun a b => Apart (a, 152) (b, 152) := by
  have apart := h.apart
  simp only [selectionParts, List.pairwise_cons, List.pairwise_append, List.forall_mem_cons,
    List.forall_mem_append, List.forall_mem_map] at apart
  obtain ⟨_, _, _, ⟨c3, c4, c5⟩, _, ⟨_, entries, d5⟩, e5⟩ := apart
  exact ⟨c3, c4, c5, e5, d5, List.pairwise_map.mp entries⟩

/-- A function with a part `Q` of the stack can search the entry `k` in the set of candidates. -/
theorem SelectionAt.search (h : SelectionAt p H S K V m) (part : Part Q S) (mem : k ∈ K.known)
    (shown : Shown p.readable 8 (a, 8)) (value : readLE m a 8 = k) (clear : Apart Q (a, 8)) :
    TipSearch p H Q (K.state + 160#64) V.tips V.key K.tree.ranks k a m := by
  obtain ⟨_, _, _, tips, _, entries⟩ := h.below
  have slice (e : Word) : Part (e + 40#64, 104) (e, 152) :=
    .at_ (s := (e, 152)) 40#64 104 (Nat.le_of_ble_eq_true rfl)
  exact ⟨h.tips, fun x inside => (h.entries _ (h.known x inside)).rank, (h.entries k mem).rank,
    shown, value, used_part (h.used S (.head _)) part, fun q inside => (tips q inside).mono part,
    fun x inside => ((entries _ (h.known x inside)).mono part).mono_right (slice _),
    ((entries k mem).mono part).mono_right (slice k), clear⟩

end BtcLean.Impl.ISA.RV64.Chain
