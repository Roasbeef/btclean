import Shrincs.SliceFacts

/-!
  # Disjoint output windows for the signing workers

  A FORS worker writes one signature into the corresponding window. The
  XMSS workers in the same pool do not touch that buffer.

  Checked claims:
  * `ownChunks` splits a slice into equal windows and rejoins them.
  * `workerPrefix` adds workers that do not access the slice.
-/

namespace Perennial.ShrincsGo
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Window `i` of a byte slice partitioned into pieces of length `n`. -/
noncomputable def chunk (s : GoSlice) (n i : Nat) : GoSlice :=
  slice.slice s w8 (W64 ((i * n : Nat) : Int)) (W64 ((i * n + n : Nat) : Int))

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
/-- The last workers need no access to an output used by the first `k` workers. -/
theorem workerPrefix (R : Nat → IProp GF) (k m : Nat) (hm : k ≤ m) :
    iprop([∗list] i ∈ List.range k, R i) ⊣⊢
      iprop([∗list] i ∈ List.range m, if i < k then R i else emp) := by
  induction m, hm using Nat.le_induction with
  | base =>
    apply BiEntails.of_eq
    apply BigSepL.bigSepL_eq
    intro j i hi
    have h := List.mem_range.mp (List.mem_of_getElem? hi)
    rw [ite_eq_left h]
  | succ m hm ih =>
    rw [List.range_succ]
    refine ih.trans (BiEntails.trans ?_ BigSepL.bigSepL_snoc.symm)
    rw [ite_eq_right (Nat.not_lt.mpr hm)]
    exact sep_emp.symm

private theorem ownChunksPrefix (s : GoSlice) (dq : DFrac) (k n : Nat)
    (hk : 0 < k) (h : k * n < 2 ^ 63) (bs : List w8) (hb : bs.length = k * n) :
    (slice.slice s w8 (W64 0) (W64 ((k * n : Nat) : Int)) ↦*{dq} bs : IProp GF) ⊣⊢
      (iprop([∗list] i ∈ List.range k,
        chunk (GF := GF) s n i ↦*{dq} (bs.drop (i * n)).take n) : IProp GF) := by
  induction k, hk using Nat.le_induction generalizing bs with
  | base =>
    rw [show List.range 1 = [0] from rfl]
    refine BiEntails.trans ?_ BigSepL.bigSepL_singleton.symm
    simp only [chunk, Nat.one_mul, Nat.zero_mul, Nat.zero_add, List.drop_zero,
      List.take_of_length_le (show bs.length ≤ n by simp [hb])]
    exact .rfl
  | succ k hk ih =>
    rw [Nat.succ_mul] at h hb ⊢
    have h0 : sint.Z (W64 0) = 0 := rfl
    have h1 := sint_W64_nat (k * n) (by omega)
    have h2 := sint_W64_nat (k * n + n) h
    have sp := ownSlice_split (V := w8) (GF := GF) (W64 ((k * n : Nat) : Int)) s dq bs
      (W64 0) (W64 ((k * n + n : Nat) : Int)) ⟨by omega, by omega, by omega⟩
    rw [sint_nat_W64_nat _ (by omega), show sint.nat (W64 0) = 0 from rfl,
      Nat.sub_zero] at sp
    rw [List.range_succ]
    refine sp.trans (BiEntails.trans ?_ BigSepL.bigSepL_snoc.symm)
    apply sep_congr
    · refine (ih (by omega) _ (by simp; omega)).trans ?_
      apply BiEntails.of_eq
      apply BigSepL.bigSepL_eq
      intro j i hi
      have hin := Nat.mul_le_mul_right n
        (show i + 1 ≤ k from List.mem_range.mp (List.mem_of_getElem? hi))
      rw [Nat.succ_mul] at hin
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    · rw [List.take_of_length_le (l := bs.drop (k * n)) (by simp; omega)]
      exact .rfl

/-- A nonempty partition gives each worker exactly one disjoint slice and
recovers the original slice when all workers return. -/
theorem ownChunks (s : GoSlice) (dq : DFrac) (k n : Nat)
    (hk : 0 < k) (hs : sint.Z s.len = (k * n : Nat)) (bs : List w8) (hb : bs.length = k * n) :
    (s ↦*{dq} bs : IProp GF) ⊣⊢
      (iprop([∗list] i ∈ List.range k,
        chunk (GF := GF) s n i ↦*{dq} (bs.drop (i * n)).take n) : IProp GF) := by
  have h : k * n < 2 ^ 63 := by word
  refine (ownSlice_trivial_slice s dq bs).trans ?_
  have he : s.len = W64 ((k * n : Nat) : Int) := by
    apply BitVec.eq_of_toInt_eq
    exact hs.trans (sint_W64_nat _ h).symm
  rw [he]
  exact ownChunksPrefix s dq k n hk h bs hb

omit [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
private theorem workerBytes (B : Nat → List w8) (k n : Nat) (h : ∀ i < k, (B i).length = n) :
    ((List.range k).map B).flatten.length = k * n ∧
    ∀ i < k, (((List.range k).map B).flatten.drop (i * n)).take n = B i := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hl, hi⟩ := ih (fun i h' => h i (by omega))
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton]
    constructor
    · rw [List.length_append, hl, h k (by omega), Nat.succ_mul]
    · intro i he
      by_cases e : i = k
      · subst i
        rw [List.drop_left' hl, List.take_of_length_le (by rw [h k (by omega)])]
      have hin := Nat.mul_le_mul_right n (show i + 1 ≤ k by omega)
      rw [Nat.succ_mul] at hin
      rw [List.drop_append, hl, Nat.sub_eq_zero_of_le (by omega), List.drop_zero,
        List.take_append_of_le_length (by rw [List.length_drop, hl]; omega)]
      exact hi i (by omega)

/-- Joining the worker outputs in index order yields their concatenation. -/
theorem ownChunkRows (s : GoSlice) (dq : DFrac) (k n : Nat)
    (hk : 0 < k) (hs : sint.Z s.len = (k * n : Nat)) (B : Nat → List w8)
    (hb : ∀ i < k, (B i).length = n) :
    (s ↦*{dq} ((List.range k).map B).flatten : IProp GF) ⊣⊢
      (iprop([∗list] i ∈ List.range k,
        chunk (GF := GF) s n i ↦*{dq} B i) : IProp GF) := by
  obtain ⟨hl, hi⟩ := workerBytes B k n hb
  refine (ownChunks s dq k n hk hs _ hl).trans ?_
  apply BiEntails.of_eq
  apply BigSepL.bigSepL_eq
  intro j i h
  rw [hi i (List.mem_range.mp (List.mem_of_getElem? h))]


end Perennial.ShrincsGo
