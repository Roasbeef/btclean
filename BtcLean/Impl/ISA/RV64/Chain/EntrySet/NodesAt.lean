import BtcLean.Impl.ISA.RV64.Chain.Shape
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.TreeLibrary.Movable

/-!
  # The nodes of a set in memory

  A `std::set` whose elements have eight bytes is a tree of blocks with 40 bytes. The first
  32 bytes of a block are its links. The element follows. The order of the elements is not part
  of this file, because it depends on the set.

  Checked claims:
  * `NodesAt.across`, `NodesAt.since`: the nodes survive a step that changes other memory in use.
  * `NodesAt.movable`: the functions for red-black trees may change the links.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The memory of a set with the header `h` and the nodes `xs`. -/
def setParts (h : Word) (xs : List Word) : List (Word × Nat) := (h, 40) :: xs.map fun x => (x, 40)

/-- The set with the header `h`. Its nodes form the tree `t` and hold the elements `key`. -/
structure NodesAt (p : Permissions) {ok : Word → Prop} (H : Heap ok) (h : Word) (t : Shape)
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
  /-- The elements. -/
  holds : ∀ x ∈ t.list, readLE m (x + 32#64) 8 = key x

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {h : Word} {t : Shape}
  {key : Word → Word} {m heap : Memory}

/-- A node is a part of the set. -/
theorem node_part {x : Word} {xs : List Word} (mem : x ∈ xs) : (x, 40) ∈ setParts h xs :=
  .tail _ (List.mem_map_of_mem (f := fun x => (x, 40)) mem)

/-- Every part of the set is in use. -/
theorem NodesAt.used (s : NodesAt p H h t key m) :
    ∀ q ∈ setParts h t.list, H.Owned m q.1 q.2 := by
  intro q mem
  simp only [setParts, List.mem_cons, List.mem_map] at mem
  rcases mem with rfl | ⟨x, mem, rfl⟩
  · exact s.taken
  · exact H.inside _ _ _ (s.live x mem)

/-- The nodes survive a step that changes or returns other memory in use. -/
theorem NodesAt.across {gone S : List (Word × Nat)} {c : Nat} (s : NodesAt p H h t key m)
    (step : Since H gone S c m heap) (some : ∀ q ∈ gone, 0 < q.2)
    (gap : ∀ q ∈ gone ++ S, ∀ s ∈ setParts h t.list, Apart q s) : NodesAt p H h t key heap := by
  have part (q : Word × Nat) (mem : q ∈ setParts h t.list) : Copy m heap q.1 q.1 q.2 :=
    fun _ lt => step.keeps.byte (s.used q mem) (fun a inside => (gap a inside q mem).reads) lt
  have node (x : Word) (mem : x ∈ t.list) : Copy m heap x x 40 := part (x, 40) (node_part mem)
  refine { s with
    taken := fun i lt => step.used _ (s.taken i lt) (outside_iff.mpr fun q mem hit =>
      gap q (List.mem_append_left _ mem) (h, 40) (.head _) _ hit (hits_offset lt))
    tree := s.tree.copied (copy_head (k := 32) (part (h, 40) (.head _)) (by decide : 32 ≤ 40))
      fun x mem => copy_head (node x mem) (by decide)
    live := fun x mem => step.blocks x 40 (by decide) (s.tree.tree.nonzero x mem) (s.live x mem)
      fun q inside eq => gap q (List.mem_append_left _ inside) (x, 40) (node_part mem) x
        (by rw [Hits, eq, BitVec.sub_self]; exact some q inside) (by simp [Hits])
    holds := fun x mem => ?_ }
  have := node x mem
  rw [← s.holds x mem]
  rv_fact

/-- The nodes survive a step that changes other memory in use. -/
theorem NodesAt.since {S : List (Word × Nat)} {c : Nat} (s : NodesAt p H h t key m)
    (step : Since H [] S c m heap) (gap : ∀ q ∈ S, ∀ s ∈ setParts h t.list, Apart q s) :
    NodesAt p H h t key heap := s.across step (by simp) gap

/-- The tree functions with the stack `q` may change the links. -/
theorem NodesAt.movable {q : Word × Nat} (s : NodesAt p H h t key m)
    (gap : ∀ s ∈ setParts h t.list, Apart q s) : Movable p q (h :: t.list) := by
  have object := s.object
  have inside (x : Word) (mem : x ∈ h :: t.list) :
      Owned p.readable p.writable 8 (x, 40) ∧ (x, 40) ∈ setParts h t.list := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨object, .head _⟩
    · exact ⟨s.own x mem, node_part mem⟩
  refine ⟨fun x mem => ?_, fun x mem => ?_, ?_⟩
  · have := (inside x mem).1
    region
  · exact (gap _ (inside x mem).2).mono_right (by region)
  · have all : ((h :: t.list).map fun x => (x, 40)).Pairwise Apart := s.apart
    exact (List.pairwise_map.mp all).imp fun gap =>
      (gap.mono (.head (by decide))).mono_right (.head (by decide))

end BtcLean.Impl.ISA.RV64.Chain
