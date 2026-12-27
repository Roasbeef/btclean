import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.EntrySet.PointersAt

/-!
  # The heights of a branch in Core

  Core tests with `GetAncestor` whether an entry belongs to a branch. It takes the entry of the
  branch at the height of the other entry and compares the addresses.

  Checked claims:
  * `BranchAt.ancestor`: an entry of a branch is the entry at its height.
  * `ancestor_mem`: the entry at a height belongs to the branch.
  * `PointersAt.nodup`: the nodes of a set and its header are different.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {es : Branch} {e : Word × BlockHeader} {m : Memory} {h : Nat}

/-- An entry of a branch is the entry at its height. -/
theorem BranchAt.ancestor (b : BranchAt p es m) (mem : e ∈ es)
    (height : readLE m (e.1 + 24#64) 4 = BitVec.ofNat 64 h) (low : h < 2 ^ 31) :
    h < es.length ∧ (es.below h).tip = e.1 := by
  induction es with
  | nil => simp at mem
  | cons x rest ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · have small := b.1.small
      have same : h = rest.length := by
        have := congrArg BitVec.toNat (height.symm.trans b.1.height)
        simp only [BitVec.toNat_ofNat] at this
        omega
      subst same
      refine ⟨by simp, ?_⟩
      rw [show rest.length = (e :: rest).length - 1 by simp, below_top]
      rfl
    · obtain ⟨lt, tip⟩ := ih b.2 mem
      exact ⟨by rw [List.length_cons]; omega, by rw [below_cons lt]; exact tip⟩

/-- The entry at a height belongs to the branch. -/
theorem ancestor_mem (lt : h < es.length) : ∃ e ∈ es, (es.below h).tip = e.1 := by
  have some : es.drop (es.length - 1 - h) ≠ [] := by
    simp only [ne_eq, List.drop_eq_nil_iff]
    omega
  cases eq : es.drop (es.length - 1 - h) with
  | nil => exact absurd eq some
  | cons e rest =>
    exact ⟨e, List.mem_of_mem_drop (eq ▸ List.mem_cons_self), by rw [Branch.below, eq]; rfl⟩

/-- The nodes of a set and its header are different. -/
theorem PointersAt.nodup {ok : Word → Prop} {H : Heap ok} {a : Word} {t : Shape}
    {key : Word → Word} (s : PointersAt p H a t key m) : (a :: t.list).Nodup := by
  have apart : ((a :: t.list).map fun x => (x, 40)).Pairwise Apart := s.apart
  exact (List.pairwise_map.mp apart).imp fun apart => apart_ne apart (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.Chain
