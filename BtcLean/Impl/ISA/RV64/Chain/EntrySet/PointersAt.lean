import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary

/-!
  # A set of index entries in memory

  A `std::set<CBlockIndex*>` is a tree of blocks with 40 bytes. The first 32 bytes
  of a block are its links. The address of an index entry follows. The set is in the
  order of these addresses.

  Checked claims:
  * `PointersAt.since`: the set survives a step that changes other memory in use.
  * `PointersAt.movable`: the functions for red-black trees may change its links.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The memory of a set with the header `h` and the nodes `xs`. -/
def setParts (h : Word) (xs : List Word) : List (Word × Nat) := (h, 40) :: xs.map fun x => (x, 40)

/-- The set with the header `h`. Its nodes form the tree `t` and hold the addresses `key`. -/
structure PointersAt (p : Permissions) {ok : Word → Prop} (H : Heap ok) (h : Word) (t : Shape)
    (key : Word → Word) (m : Memory) : Prop where
  /-- The program may use the header and the number of nodes. -/
  object : Owned p.readable p.writable 8 (h, 40)
  /-- They are in use. -/
  taken : H.Owned m h 40
  /-- The links. -/
  tree : SetHeader m h t
  /-- The program may use the nodes. -/
  own : ∀ x ∈ t.list, Owned p.readable p.writable 8 (x, 40)
  /-- Each node is a block. -/
  live : ∀ x ∈ t.list, H.block m x 40
  /-- The parts do not overlap. -/
  apart : (setParts h t.list).Pairwise Apart
  /-- The addresses. -/
  holds : ∀ x ∈ t.list, readLE m (x + 32#64) 8 = key x
  /-- They are in order. -/
  sorted : t.list.Pairwise fun x y => (key x).toNat < (key y).toNat

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h : Word} {t : Shape}
  {key : Word → Word} {m heap : Memory}

/-- Every part of the set is in use. -/
theorem PointersAt.used (s : PointersAt p H h t key m) :
    ∀ q ∈ setParts h t.list, H.Owned m q.1 q.2 := by
  intro q mem
  simp only [setParts, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | ⟨x, mem, rfl⟩
  · exact s.taken
  · exact H.inside _ _ _ (s.live x mem)

/-- The set survives a step that changes other memory in use. -/
theorem PointersAt.since {S : List (Word × Nat)} {c : Nat} (s : PointersAt p H h t key m)
    (step : Since H [] S c m heap) (gap : ∀ q ∈ S, ∀ s ∈ setParts h t.list, Apart q s) :
    PointersAt p H h t key heap := by
  have part (q : Word × Nat) (mem : q ∈ setParts h t.list) : Copy m heap q.1 q.1 q.2 :=
    step.copy (s.used q mem) fun s inside => gap s inside q mem
  have node (x : Word) (mem : x ∈ t.list) : Copy m heap x x 40 :=
    part (x, 40) (by simp [setParts, mem])
  refine { s with
    taken := step.owned s.taken
    tree := s.tree.copied (copy_head (k := 32) (part (h, 40) (.head _)) (by decide : 32 ≤ 40))
      fun x mem => copy_head (node x mem) (by decide)
    live := fun x mem => step.blocks x 40 (by decide) (s.tree.tree.nonzero x mem) (s.live x mem)
      (by simp)
    holds := fun x mem => ?_ }
  have := node x mem
  rw [← s.holds x mem]
  rv_fact

/-- The tree functions with the stack `q` may change the links. -/
theorem PointersAt.movable {q : Word × Nat} (s : PointersAt p H h t key m)
    (gap : ∀ s ∈ setParts h t.list, Apart q s) : Movable p q (h :: t.list) := by
  have object := s.object
  have inside (x : Word) (mem : x ∈ h :: t.list) :
      Owned p.readable p.writable 8 (x, 40) ∧ (x, 40) ∈ setParts h t.list := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨object, .head _⟩
    · exact ⟨s.own x mem, by simp [setParts, mem]⟩
  refine ⟨fun x mem => ?_, fun x mem => ?_, ?_⟩
  · have := (inside x mem).1
    region
  · exact (gap _ (inside x mem).2).mono_right (by region)
  · have all : ((h :: t.list).map fun x => (x, 40)).Pairwise Apart := s.apart
    exact (List.pairwise_map.mp all).imp fun gap =>
      (gap.mono (.head (by decide))).mono_right (.head (by decide))

end BtcLean.Impl.ISA.RV64.Chain
