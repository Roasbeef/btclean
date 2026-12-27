import BtcLean.Impl.ISA.RV64.Chain.BestStore
import BtcLean.Impl.ISA.RV64.Chain.BtcdLock
import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.IndexLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.ViewIn

/-!
  # The block index and the view of the best chain in memory

  The status bytes of the nodes are ranges of their own, because btcd changes them when
  it connects a block. All other fields of a node are inputs.

  Checked claims:
  * `BestIndex.same`: unchanged memory keeps the index and the view.
  * `BestIndex.far`: the coins meet no other range.
  * `BestIndex.renew`: the coins may move to other ranges.
  * `BestIndex.near`: the set meets no other range.
  * `BestIndex.alone`: a status byte meets no other range besides the set.
  * `BestIndex.remark`: the set and the status bytes may change.
  * `BestIndex.build`: everything but the status bytes may change.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The index is at `i`. The view at `v` has the chain with the headers `l`, and its last
node is `t`. The node `x` has the status `W x`. No lock is taken. -/
structure BestIndex (G : Program) (V : IndexView) (S : Given) (m : Memory) (i v : Word)
    (s : BestStore) (t : Word) (l : List BlockHeader) (W : Word → Word) : Prop where
  /-- The lock of the index is free. -/
  lock : LockAt m (i + 24#64) 0#64 0#64 0#64
  /-- The lock of the view is free. -/
  free : readLE m v 4 = 0#64
  /-- The set has the nodes that the database does not have yet. -/
  marks : V.marks m (readLE m (i + 56#64) 8) s.marks s.dirty
  /-- They are nodes of known blocks. -/
  dirty : ∀ x ∈ s.dirty, (x + 112#64, 1) ∈ s.status ∧ ∃ h r, ChainAt G S x (h :: r)
  /-- The view. -/
  view : ViewIn G S m v s.array t s.room l
  /-- The chain has a block. -/
  some : l ≠ []
  /-- The program may write the array. -/
  array : Owned G.p.readable G.p.writable 8 (s.array, 8 * s.room)
  /-- It may write the status bytes. -/
  bytes : ∀ r ∈ s.status, Owned G.p.readable G.p.writable 1 r
  /-- Their values. -/
  status : ∀ x, (x + 112#64, 1) ∈ s.status → readLE m (x + 112#64) 1 = W x
  /-- Two of them do not meet. -/
  single : ∀ r ∈ s.status, ∀ r' ∈ s.status, r ≠ r' → Apart r r'
  /-- The array meets no other range. -/
  apart : Away (s.array, 8 * s.room) (s.status ++ (s.marks ++ s.coins))
  /-- The status bytes meet neither the set nor the coins. -/
  apart₁ : ∀ r ∈ s.status, Away r (s.marks ++ s.coins)
  /-- The set does not meet the coins. -/
  apart₂ : ∀ r ∈ s.marks, Away r s.coins
  /-- No range of the storage is on the stack. -/
  off : ∀ r ∈ s.ranges, Off G r

variable {G : Program} {V : IndexView} {S : Given} {m heap : Memory} {i v t : Word} {s : BestStore}
  {l : List BlockHeader} {W : Word → Word}

/-- Unchanged memory keeps the index and the view. A call may have used the locks. -/
theorem BestIndex.same (h : BestIndex G V S m i v s t l W) (lib : IndexLibrary G V)
    (lock : LockAt heap (i + 24#64) 0#64 0#64 0#64) (two : Same (i + 56#64, 8) m heap)
    (three : Same (v + 8#64, 24) m heap) (free : readLE heap v 4 = 0#64)
    (four : ∀ r ∈ s.ranges, Same r m heap) : BestIndex G V S heap i v s t l W :=
  { h with
    lock := lock
    free := free
    marks := by
      rw [two.read .refl]
      exact lib.marks_same h.marks fun r mem => four r (.tail _
        (List.mem_append_right _ (List.mem_append_left _ mem)))
    status := fun x mem => ((four _ (.tail _ (List.mem_append_left _ mem))).read .refl).trans
      (h.status x mem)
    view := h.view.same three (four _ (.head _)) }

/-- The coins meet no other range. -/
theorem BestIndex.far (h : BestIndex G V S m i v s t l W) : ∀ r ∈ s.coins, Away r s.others :=
  fun r mem r' one => by
    rcases List.mem_cons.mp one with rfl | one
    · exact (h.apart r (List.mem_append_right _ (List.mem_append_right _ mem))).symm
    · rcases List.mem_append.mp one with one | one
      · exact (h.apart₁ r' one r (List.mem_append_right _ mem)).symm
      · exact (h.apart₂ r' one r mem).symm

/-- The coins may move to other ranges. -/
theorem BestIndex.renew (h : BestIndex G V S m i v s t l W) {cs : List (Word × Nat)}
    (far : ∀ r ∈ cs, Away r s.others)
    (off : ∀ r ∈ cs, Off G r) : BestIndex G V S m i v { s with coins := cs } t l W :=
  { h with
    apart := fun r mem => by
      rcases List.mem_append.mp mem with one | mem
      · exact h.apart r (List.mem_append_left _ one)
      · rcases List.mem_append.mp mem with one | one
        · exact h.apart r (List.mem_append_right _ (List.mem_append_left _ one))
        · exact (far r one _ (.head _)).symm
    apart₁ := fun r mem r' one => by
      rcases List.mem_append.mp one with one | one
      · exact h.apart₁ r mem r' (List.mem_append_left _ one)
      · exact (far r' one r (.tail _ (List.mem_append_left _ mem))).symm
    apart₂ := fun r mem r' one => (far r' one r (.tail _ (List.mem_append_right _ mem))).symm
    off := List.forall_mem_cons.mpr ⟨h.off _ (.head _), fun r mem => by
      rcases List.mem_append.mp mem with one | mem
      · exact h.off r (.tail _ (List.mem_append_left _ one))
      · rcases List.mem_append.mp mem with one | one
        · exact h.off r (.tail _ (List.mem_append_right _ (List.mem_append_left _ one)))
        · exact off r one⟩ }

/-- The set meets no other range. -/
theorem BestIndex.near (h : BestIndex G V S m i v s t l W) : ∀ r ∈ s.marks, Away r s.rest :=
  fun r mem r' one => by
    rcases List.mem_cons.mp one with rfl | one
    · exact (h.apart r (List.mem_append_right _ (List.mem_append_left _ mem))).symm
    · rcases List.mem_append.mp one with one | one
      · exact (h.apart₁ r' one r (List.mem_append_left _ mem)).symm
      · exact h.apart₂ r mem r' one

/-- A status byte meets no other range besides the set. -/
theorem BestIndex.alone (h : BestIndex G V S m i v s t l W) {r : Word × Nat} (mem : r ∈ s.status) :
    ∀ r' ∈ s.rest, r' ≠ r → Apart r' r := fun r' one ne => by
  rcases List.mem_cons.mp one with rfl | one
  · exact h.apart r (List.mem_append_left _ mem)
  · rcases List.mem_append.mp one with one | one
    · exact h.single r' one r mem ne
    · exact (h.apart₁ r mem r' (List.mem_append_right _ one)).symm

/-- The set may move to other ranges, and the status bytes may change. -/
theorem BestIndex.remark (h : BestIndex G V S m i v s t l W) {hs : List (Word × Nat)}
    {K : Finset Word} {W' : Word → Word} (lock : LockAt heap (i + 24#64) 0#64 0#64 0#64)
    (free : readLE heap v 4 = 0#64) (three : Same (v + 8#64, 24) m heap)
    (four : Same (s.array, 8 * s.room) m heap)
    (marks : V.marks heap (readLE heap (i + 56#64) 8) hs K)
    (dirty : ∀ x ∈ K, (x + 112#64, 1) ∈ s.status ∧ ∃ h r, ChainAt G S x (h :: r))
    (status : ∀ x, (x + 112#64, 1) ∈ s.status → readLE heap (x + 112#64) 1 = W' x)
    (far : ∀ r ∈ hs, Away r s.rest) (off : ∀ r ∈ hs, Off G r) :
    BestIndex G V S heap i v { s with marks := hs, dirty := K } t l W' :=
  { h with
    lock := lock
    free := free
    marks := marks
    dirty := dirty
    view := h.view.same three four
    status := status
    apart := fun r mem => by
      rcases List.mem_append.mp mem with one | mem
      · exact h.apart r (List.mem_append_left _ one)
      · rcases List.mem_append.mp mem with one | one
        · exact (far r one _ (.head _)).symm
        · exact h.apart r (List.mem_append_right _ (List.mem_append_right _ one))
    apart₁ := fun r mem r' one => by
      rcases List.mem_append.mp one with one | one
      · exact (far r' one r (BestStore.rest_status mem)).symm
      · exact h.apart₁ r mem r' (List.mem_append_right _ one)
    apart₂ := fun r mem r' one => far r mem r' (BestStore.rest_coins one)
    off := fun r mem => (BestStore.mem_remark.mp mem).elim (off r) fun mem =>
      h.off r (BestStore.rest_sub mem) }

/-- Everything but the status bytes may change. -/
theorem BestIndex.build (h : BestIndex G V S m i v s t l W) {s' : BestStore} {t' : Word}
    {l' : List BlockHeader} (same : s'.status = s.status)
    (lock : LockAt heap (i + 24#64) 0#64 0#64 0#64) (free : readLE heap v 4 = 0#64)
    (marks : V.marks heap (readLE heap (i + 56#64) 8) s'.marks s'.dirty) (clean : s'.dirty = ∅)
    (view : ViewIn G S heap v s'.array t' s'.room l') (some : l' ≠ [])
    (array : Owned G.p.readable G.p.writable 8 (s'.array, 8 * s'.room))
    (bytes : ∀ r ∈ s.status, Same r m heap)
    (apart : Away (s'.array, 8 * s'.room) (s'.marks ++ s'.coins))
    (apart₂ : ∀ r ∈ s'.marks, Away r s'.coins)
    (far : ∀ r ∈ (s'.array, 8 * s'.room) :: (s'.marks ++ s'.coins), Away r s.status)
    (off : ∀ r ∈ (s'.array, 8 * s'.room) :: (s'.marks ++ s'.coins), Off G r) :
    BestIndex G V S heap i v s' t' l' W where
  lock := lock
  free := free
  marks := marks
  dirty x mem := absurd (clean ▸ mem) (Finset.notMem_empty x)
  view := view
  some := some
  array := array
  bytes := same ▸ h.bytes
  status x mem := by
    rw [same] at mem
    exact ((bytes _ mem).read .refl).trans (h.status x mem)
  single := same ▸ h.single
  apart r mem := (List.mem_append.mp mem).elim (fun mem => far _ (.head _) r (same ▸ mem)) (apart r)
  apart₁ r mem r' one := (far r' (.tail _ one) r (same ▸ mem)).symm
  apart₂ := apart₂
  off r mem := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact off _ (.head _)
    · rcases List.mem_append.mp mem with mem | mem
      · exact h.off r (.tail _ (List.mem_append_left _ (same ▸ mem)))
      · exact off r (.tail _ mem)

end BtcLean.Impl.ISA.RV64.Chain
