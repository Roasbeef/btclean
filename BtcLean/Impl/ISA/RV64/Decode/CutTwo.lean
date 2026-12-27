import BtcLean.Impl.ISA.RV64.Decode.TxState

/-!
  # One element of two arrays

  A loop fills an array of records and an array of pointers. Each step writes one
  element of both.

  Checked claims:

  * `ArenaOwn.cut`: the two elements are ranges of their own.
  * `ArenaOwn.uncut`: they join their arrays again.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The other elements of the two arrays. The array at `A` has `c` elements of `n`
bytes and the array at `P` has `c` pointers. The element `i` is left out. -/
def otherRanges (A P : Word) (n c i : Nat) : List (Word × Nat) :=
  [(A, n * i), (A + BitVec.ofNat 64 (n * i + n), n * c - (n * i + n)), (P, 8 * i),
    (P + BitVec.ofNat 64 (8 * i + 8), 8 * c - (8 * i + 8))]

/-- The element `i` of both arrays and the other elements. -/
def cutTwo (A P : Word) (n c i : Nat) (W : List (Word × Nat)) : List (Word × Nat) :=
  (A + BitVec.ofNat 64 (n * i), n) :: (P + BitVec.ofNat 64 (8 * i), 8) ::
    (otherRanges A P n c i ++ W)

variable {G : Program} {S : Given} {B : Activation} {sp : Word}
  {ks W : List (Word × Nat)} {m : Memory} {a A P : Word} {s : Arena} {n c i : Nat}

/-- Up to the order this is a cut of one array behind the other. -/
theorem cutTwo_perm : (cutRanges P (8 * c) (8 * i) 8 ++
    (cutRanges A (n * c) (n * i) n ++ W)).Perm (cutTwo A P n c i W) := by
  unfold cutTwo otherRanges cutRanges
  refine (List.perm_append_comm_assoc _ _ _).trans ?_
  simp only [List.cons_append, List.nil_append]
  refine .cons _ ?_
  refine (List.Perm.cons _ (List.Perm.swap _ _ _)).trans ?_
  refine (List.Perm.swap _ _ _).trans ?_
  exact .cons _ (.refl _)

/-- The parts and the arrays have the same addresses. -/
theorem cutTwo_points (lt : i < c) : Inside (cutTwo A P n c i W)
      ((A, n * c) :: (P, 8 * c) :: W) ∧
    Inside ((A, n * c) :: (P, 8 * c) :: W) (cutTwo A P n c i W) := by
  have fit : n * i + n ≤ n * c := Nat.mul_le_mul_left n lt
  have fit' : 8 * i + 8 ≤ 8 * c := by omega
  constructor
  · intro q mem x hit
    obtain ⟨u, one, two⟩ := cut_points (d := P) (L := cutRanges A (n * c) (n * i) n ++ W) fit' q
      (cutTwo_perm.mem_iff.mpr mem) x hit
    rcases List.mem_cons.mp one with rfl | one
    · exact ⟨_, .tail _ (.head _), two⟩
    obtain ⟨v, three, four⟩ := cut_points (d := A) (L := W) fit u one x two
    rcases List.mem_cons.mp three with rfl | three
    · exact ⟨_, .head _, four⟩
    · exact ⟨v, .tail _ (.tail _ three), four⟩
  · intro q mem x hit
    have last {u : Word × Nat} (mem : u ∈ cutRanges P (8 * c) (8 * i) 8 ++
        (cutRanges A (n * c) (n * i) n ++ W)) (hit : Hits u x) :
        ∃ v ∈ cutTwo A P n c i W, Hits v x := ⟨u, cutTwo_perm.mem_iff.mp mem, hit⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨u, one, two⟩ := points_cut (d := A) (L := W) fit _ (.head _) x hit
      exact last (List.mem_append_right _ one) two
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨u, one, two⟩ := points_cut (d := P) (L := cutRanges A (n * c) (n * i) n ++ W)
        fit' _ (.head _) x hit
      exact last one two
    · exact last (List.mem_append_right _ (List.mem_append_right _ mem)) hit

/-- The parts do not meet. -/
theorem cutTwo_pairs (h : ((A, n * c) :: (P, 8 * c) :: W).Pairwise Apart) (lt : i < c)
    (small : n * c < 2 ^ 63) (small' : 8 * c < 2 ^ 63) :
    (cutTwo A P n c i W).Pairwise Apart := by
  have fit : n * i + n ≤ n * c := Nat.mul_le_mul_left n lt
  have one := pairs_cut h fit small
  have two : ((P, 8 * c) :: (cutRanges A (n * c) (n * i) n ++ W)).Pairwise Apart :=
    (List.Perm.pairwise_iff (fun h => h.symm) List.perm_middle).mp one
  exact (cutTwo_perm.pairwise_iff fun h => h.symm).mp
    (pairs_cut two (o := 8 * i) (j := 8) (by omega) small')

/-- The other ranges do not meet each other. -/
theorem ArenaOwn.others (h : ArenaOwn G S B sp ks W m a s) : W.Pairwise Apart :=
  (List.pairwise_append.mp (List.pairwise_append.mp h.pairs).2.1).2.1

/-- The two elements are ranges of their own. -/
theorem ArenaOwn.cut (h : ArenaOwn G S B sp ks ((A, n * c) :: (P, 8 * c) :: W) m a s)
    (lt : i < c) (small : n * c < 2 ^ 63) (small' : 8 * c < 2 ^ 63) :
    ArenaOwn G S B sp ks (cutTwo A P n c i W) m a s :=
  h.over (cutTwo_points lt).1 (cutTwo_pairs h.others lt small small')

/-- They join their arrays again. -/
theorem ArenaOwn.uncut (h : ArenaOwn G S B sp ks (cutTwo A P n c i W) m a s)
    (pairs : ((A, n * c) :: (P, 8 * c) :: W).Pairwise Apart) (lt : i < c) :
    ArenaOwn G S B sp ks ((A, n * c) :: (P, 8 * c) :: W) m a s :=
  h.over (cutTwo_points lt).2 pairs

end BtcLean.Impl.ISA.RV64.Decode
