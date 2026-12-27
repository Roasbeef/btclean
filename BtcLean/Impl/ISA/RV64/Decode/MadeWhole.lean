import BtcLean.Impl.ISA.RV64.Decode.ArenaMade
import BtcLean.Impl.ISA.RV64.Decode.ArenaStart

/-!
  # The whole chunks behind a call

  Checked claims:

  * `ArenaMade.apart`: the array, the whole chunks and the other ranges do not meet.
  * `ArenaMade.whole`: all of them are new for the caller, except for the ranges that it gave to
    the function.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {m heap : Memory} {a : Word} {old N : List (Word × Nat)} {t : Arena}

/-- The array, the chunks and the other ranges do not meet. -/
theorem ArenaMade.apart (h : ArenaMade G m heap a old N t) :
    (arenaRanges t ++ N).Pairwise Apart := by
  have all := h.pairs
  unfold arenaRanges
  rcases h.at_.shape with ⟨none, _⟩ | ⟨front, b, eq⟩
  · unfold Arena.open Arena.kept at all
    rw [none] at all ⊢
    refine List.Pairwise.sublist ?_ all
    simp only [chunkRanges, List.flatMap_nil, List.cons_append, List.nil_append,
      List.getLast?_nil, Option.toList_none, List.map_nil, List.dropLast_nil]
    exact ((List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)).cons_cons _
  · unfold Arena.open Arena.kept Arena.free at all
    rw [eq] at all ⊢
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.toList_some,
      List.map_cons, List.map_nil, List.dropLast_concat, List.cons_append, List.nil_append] at all
    have turn : ∀ (x y z : Word × Nat) (L : List (Word × Nat)),
        (x :: y :: z :: L).Perm (y :: z :: x :: L) := fun x y z L =>
      (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
    have merged := pairs_merge ((List.Perm.pairwise_iff (fun h => h.symm) (turn _ _ _ _)).mp all)
    rw [ranges_append, List.cons_append, List.append_assoc]
    refine (List.Perm.pairwise_iff (fun h => h.symm) ?_).mp merged
    refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)
    exact (List.Perm.swap _ _ _).trans
      (List.perm_append_comm_assoc (chunkRanges front) [(b, 24), (t.data, t.size)] N).symm

/-- The array, the chunks and the other ranges are new for the caller. -/
theorem ArenaMade.whole (h : ArenaMade G m heap a old N t) :
    ∀ q ∈ arenaRanges t ++ N, Fresh G m heap old q := by
  intro q mem
  have all := h.fresh
  unfold arenaRanges at mem
  rcases List.mem_append.mp mem with mem | mem
  swap
  · exact all q (List.mem_append_right _ (List.mem_append_right _ mem))
  rcases List.mem_cons.mp mem with rfl | mem
  · exact all _ (.head _)
  rcases h.at_.shape with ⟨none, _⟩ | ⟨front, b, eq⟩
  · rw [none] at mem
    cases mem
  · have kept : ∀ u ∈ (b, 24) :: chunkRanges front, u ∈ t.open ++ (t.kept ++ N) := fun u at_ => by
      refine List.mem_append_right _ (List.mem_append_left _ ?_)
      unfold Arena.kept
      rw [eq]
      simpa using .inr (List.mem_cons.mp at_)
    rw [eq, ranges_append] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact all q (kept q (.tail _ mem))
    · have two : q = (b, 24) ∨ q = (t.data, t.size) := by
        simpa [chunkRanges, Chunk.ranges] using mem
      rcases two with rfl | rfl
      · exact all _ (kept _ (.head _))
      · intro x hit
        exact (hits_split (o := t.off) hit).elim (all _ (.tail _ (.head _)) x)
          (all _ (.tail _ (.tail _ (.head _))) x)

end BtcLean.Impl.ISA.RV64.Decode
