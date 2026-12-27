import BtcLean.Impl.ISA.RV64.Decode.TxState

/-!
  # One part of the ranges

  A step of a loop writes one element of an array. The element becomes a range of its own
  and the other ranges keep all other addresses.

  Checked claims:

  * `exists_cut`: the element and the remaining ranges.
  * `TxState.over`: a state with other ranges for the same addresses.
  * `Except.of_cut`: everything but the element is kept.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

variable {G : Program} {S : Given} {r : Nat → Word} {A : Activation} {f d : Word}
  {rate spare k N o j : Nat} {V W L K : List (Word × Nat)} {m heap heap' : Memory} {s : Arena}
  {bs : List UInt8} {z : Word × Nat}

/-- The part at offset `o` of one range is a range of its own. -/
theorem exists_cut {R : List (Word × Nat)} (perm : W.Perm ((d, N) :: R))
    (pairs : W.Pairwise Apart) (le : o + j ≤ N) (small : N < 2 ^ 63) :
    ∃ L, ((d + BitVec.ofNat 64 o, j) :: L).Pairwise Apart ∧
      Inside ((d + BitVec.ofNat 64 o, j) :: L) W ∧ Inside W ((d + BitVec.ofNat 64 o, j) :: L) ∧
      ∀ q ∈ R, q ∈ L := by
  refine ⟨[(d, o), (d + BitVec.ofNat 64 (o + j), N - (o + j))] ++ R,
    pairs_cut ((perm.pairwise_iff fun h => h.symm).mp pairs) le small, ?_, ?_, ?_⟩
  · intro q mem x hit
    obtain ⟨u, at_, hit⟩ := cut_points (L := R) le q mem x hit
    exact ⟨u, perm.mem_iff.mpr at_, hit⟩
  · intro q mem x hit
    exact points_cut (L := R) le q (perm.mem_iff.mp mem) x hit
  · exact fun q mem => List.mem_append_right _ mem

/-- Two parts of one array do not meet. -/
theorem parts_apart {a : Word} {n o' j' : Nat} (fit : o + j ≤ n) (fit' : o' + j' ≤ n)
    (small : n < 2 ^ 63) (far : o + j ≤ o' ∨ o' + j' ≤ o) :
    Apart (a + BitVec.ofNat 64 o, j) (a + BitVec.ofNat 64 o', j') := by
  intro x one two
  unfold Hits at one two
  dsimp only at one two
  bv_omega

/-- A state with other ranges for the same addresses. -/
theorem TxState.over (h : TxState G S r A f rate spare k W m s bs) (sub : Inside V W)
    (pairs : V.Pairwise Apart) : TxState G S r A f rate spare k V m s bs :=
  { h with own := h.own.over sub pairs }

/-- The ranges of a state do not meet. -/
theorem TxState.pairs (h : TxState G S r A f rate spare k W m s bs) : W.Pairwise Apart :=
  (List.pairwise_append.mp (List.pairwise_append.mp h.own.pairs).2.1).2.1

/-- The same behind one more range. -/
theorem TxState.over_cons {q : Word × Nat} (h : TxState G S r A f rate spare k (q :: V) m s bs)
    (sub : Inside W V) (pairs : W.Pairwise Apart) :
    TxState G S r A f rate spare k (q :: W) m s bs := by
  refine h.over (fun u mem x hit => ?_) (List.pairwise_cons.mpr ⟨fun u mem x one two => ?_, pairs⟩)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨u, .head _, hit⟩
    · obtain ⟨v, one, two⟩ := sub u mem x hit
      exact ⟨v, .tail _ one, two⟩
  · obtain ⟨v, other, hit⟩ := sub u mem x two
    exact (List.pairwise_cons.mp h.pairs).1 v other x one hit

/-- The memory only changes at `z` as far as the ranges `W` are concerned. -/
def Except (W : List (Word × Nat)) (z : Word × Nat) (m heap : Memory) : Prop :=
  ∀ q ∈ W, ∀ x, Hits q x → ¬ Hits z x → heap x = m x

/-- Everything but the element is kept. -/
theorem Except.of_cut (sub : Inside W (z :: L)) (same : ∀ q ∈ L, Same q m heap) :
    Except W z m heap := fun q mem x hit off => by
  obtain ⟨u, at_, hit⟩ := sub q mem x hit
  rcases List.mem_cons.mp at_ with rfl | at_
  · exact absurd hit off
  · exact same u at_ x hit

/-- The memory only changes where `Z` holds as far as the ranges `W` are concerned. -/
def Outside (W : List (Word × Nat)) (Z : Word → Prop) (m heap : Memory) : Prop :=
  ∀ q ∈ W, ∀ x, Hits q x → ¬ Z x → heap x = m x

/-- A range where `Z` does not hold is kept. -/
theorem Outside.same {Z : Word → Prop} (h : Outside W Z m heap) (sub : Inside [z] W)
    (off : ∀ x, Hits z x → ¬ Z x) : Same z m heap := fun x hit => by
  obtain ⟨u, mem, other⟩ := sub z (.head _) x hit
  exact h u mem x other (off x hit)

/-- A range that does not meet the element is kept. -/
theorem Except.same (h : Except W z m heap) (sub : Inside [q] W) (off : Apart q z) :
    Same q m heap := fun x hit => by
  obtain ⟨u, mem, other⟩ := sub q (.head _) x hit
  exact h u mem x other (off x hit)

end BtcLean.Impl.ISA.RV64.Decode
