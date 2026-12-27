import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.RV64.Decode.Copied
import BtcLean.Impl.ISA.RV64.Decode.CopyAt

/-!
  # A slice whose bytes are in the shared buffer

  Checked claims:

  * `Staged.same`: stores to other places keep the slice and its bytes.
  * `exists_cell`: the slice and its place in the new array are ranges of their own.
  * `CopyStep.of_cut`: a copy of the bytes keeps everything else.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The slice at `c.1` is a part of one of the ranges `W`. Its bytes `c.2` are at `p`, inside the
ranges `K`. -/
structure Staged (G : Program) (W K : List (Word × Nat)) (m : Memory) (c : Word × List UInt8)
    (p : Word) : Prop where
  /-- One range has the slice. -/
  part : ∃ d N o, (d, N) ∈ W ∧ o + 24 ≤ N ∧ N < 2 ^ 63 ∧ c.1 = d + BitVec.ofNat 64 o
  /-- The program may write the slice. -/
  own : Owned G.p.readable G.p.writable 8 (c.1, 24)
  /-- The address of the bytes. -/
  ptr : readLE m c.1 8 = p
  /-- Their number. -/
  len : readLE m (c.1 + 8#64) 8 = BitVec.ofNat 64 c.2.length
  /-- The bytes. -/
  bytes : Symbolic.Bytes m p c.2
  /-- They are staged. -/
  inside : Inside [(p, c.2.length)] K
  /-- The program may read them. -/
  shown : Shown G.p.readable 1 (p, c.2.length)

variable {G : Program} {W K L : List (Word × Nat)} {m heap : Memory} {c : Word × List UInt8}
  {p d Z : Word} {o n N T off : Nat}

/-- Stores to other places keep the slice and its bytes. -/
theorem Staged.same (h : Staged G W K m c p) (one : Same (c.1, 24) m heap)
    (two : ∀ q ∈ K, Same q m heap) : Staged G W K heap c p where
  part := h.part
  own := h.own
  ptr := (one.read (by region)).trans h.ptr
  len := (one.read (by region)).trans h.len
  bytes := Symbolic.Bytes.same h.bytes rfl fun x hit => by
    obtain ⟨u, mem, hit⟩ := h.inside _ (.head _) x hit
    exact two u mem x hit
  inside := h.inside
  shown := h.shown

/-- The slice and its place in the new array are ranges of their own. -/
private theorem exists_cell_at (pairs : ((Z, T) :: W).Pairwise Apart) (mem : (d, N) ∈ W)
    (fit : o + 24 ≤ N)
    (small : N < 2 ^ 63) (fit' : off + n ≤ T) (small' : T < 2 ^ 63) :
    ∃ L, ((d + BitVec.ofNat 64 o, 24) :: (Z + BitVec.ofNat 64 off, n) :: L).Pairwise Apart ∧
      Inside ((d + BitVec.ofNat 64 o, 24) :: (Z + BitVec.ofNat 64 off, n) :: L) ((Z, T) :: W) ∧
      Inside ((Z, T) :: W) ((d + BitVec.ofNat 64 o, 24) :: (Z + BitVec.ofNat 64 off, n) :: L) := by
  obtain ⟨L₁, pairs₁, sub₁, over₁, rest₁⟩ := exists_cut (.refl _) pairs fit' small'
  have perm : ((Z + BitVec.ofNat 64 off, n) :: L₁).Perm
      ((d, N) :: (Z + BitVec.ofNat 64 off, n) :: L₁.erase (d, N)) :=
    ((List.perm_cons_erase (rest₁ _ mem)).cons _).trans (.swap _ _ _)
  obtain ⟨L₂, pairs₂, sub₂, over₂, rest₂⟩ := exists_cut perm pairs₁ fit small
  have perm₂ := (List.perm_cons_erase (rest₂ _ (.head _))).cons (d + BitVec.ofNat 64 o, 24)
  refine ⟨_, (perm₂.pairwise_iff fun h => h.symm).mp pairs₂, fun q mem x hit => ?_,
    fun q mem x hit => ?_⟩
  · obtain ⟨u, one, two⟩ := sub₂ q (perm₂.mem_iff.mpr mem) x hit
    exact sub₁ u one x two
  · obtain ⟨u, one, two⟩ := over₁ q mem x hit
    obtain ⟨v, three, four⟩ := over₂ u one x two
    exact ⟨v, perm₂.mem_iff.mp three, four⟩

/-- The slice and its place in the new array are ranges of their own. An empty place can have
any address `w`. -/
theorem exists_cell {w : Word} (at_ : n ≠ 0 → w = Z + BitVec.ofNat 64 off)
    (pairs : ((Z, T) :: W).Pairwise Apart) (mem : (d, N) ∈ W) (fit : o + 24 ≤ N)
    (small : N < 2 ^ 63) (fit' : off + n ≤ T) (small' : T < 2 ^ 63) :
    ∃ L, ((d + BitVec.ofNat 64 o, 24) :: (w, n) :: L).Pairwise Apart ∧
      Inside ((d + BitVec.ofNat 64 o, 24) :: (w, n) :: L) ((Z, T) :: W) ∧
      Inside ((Z, T) :: W) ((d + BitVec.ofNat 64 o, 24) :: (w, n) :: L) := by
  obtain ⟨L, one, two, three⟩ := exists_cell_at pairs mem fit small fit' small'
  by_cases empty : n = 0
  swap
  · rw [at_ empty]
    exact ⟨L, one, two, three⟩
  subst empty
  have no {a x : Word} (hit : Hits (a, 0) x) : False := Nat.not_lt_zero _ hit
  obtain ⟨first, rest⟩ := List.pairwise_cons.mp one
  obtain ⟨-, last⟩ := List.pairwise_cons.mp rest
  refine ⟨L, List.pairwise_cons.mpr ⟨fun q mem x hit hit' => ?_, List.pairwise_cons.mpr
    ⟨fun _ _ _ hit => (no hit).elim, last⟩⟩, fun q mem x hit => ?_, fun q mem x hit => ?_⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact no hit'
    · exact first q (.tail _ mem) x hit hit'
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact two _ (.head _) x hit
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (no hit).elim
    · exact two q (.tail _ (.tail _ mem)) x hit
  · obtain ⟨u, at_, hit'⟩ := three q mem x hit
    rcases List.mem_cons.mp at_ with rfl | at_
    · exact ⟨_, .head _, hit'⟩
    rcases List.mem_cons.mp at_ with rfl | at_
    · exact (no hit').elim
    · exact ⟨u, .tail _ (.tail _ at_), hit'⟩

/-- The program may write the place in the new array. -/
theorem place_owned {w : Word} {read write : Word → Prop}
    (at_ : n ≠ 0 → w = Z + BitVec.ofNat 64 off) (fit : off + n ≤ T)
    (own : Owned read write 1 (Z, T)) : Owned read write 1 (w, n) := by
  by_cases empty : n = 0
  · subst empty
    have none (permit : Word → Prop) : Span permit w 0 :=
      ⟨by omega, fun i lt => absurd lt (Nat.not_lt_zero i)⟩
    exact ⟨⟨Nat.mod_one _, none _⟩, none _⟩
  · rw [at_ empty]
    exact ⟨⟨Nat.mod_one _, own.read.field _ _ fit⟩, own.write.field _ _ fit⟩

/-- An address of the place in the new array is an address of the array. -/
theorem place_part {w : Word} (at_ : n ≠ 0 → w = Z + BitVec.ofNat 64 off) (fit : off + n ≤ T)
    {x : Word} (hit : Hits (w, n) x) :
    Hits (Z, T) x ∧ Hits (Z + BitVec.ofNat 64 off, n) x := by
  have full : n ≠ 0 := fun empty => by
    subst empty
    exact Nat.not_lt_zero _ hit
  rw [at_ full] at hit
  exact ⟨RV64.Chain.part_slice fit x hit, hit⟩

/-- A range of the transaction that is not the slice is in the other ranges. -/
theorem Inside.others {z q : Word × Nat} {w : Word} (at_ : n ≠ 0 → w = Z + BitVec.ofNat 64 off)
    (h : Inside [q] W) (pairs : ((Z, T) :: W).Pairwise Apart)
    (over : Inside ((Z, T) :: W) (z :: (w, n) :: L)) (fit : off + n ≤ T)
    (far : Apart q z) : Inside [q] L := fun u mem x hit => by
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨v, one, two⟩ := h _ (.head _) x hit
  obtain ⟨u, at', hit'⟩ := over v (.tail _ one) x two
  rcases List.mem_cons.mp at' with rfl | at'
  · exact absurd hit' (far x hit)
  rcases List.mem_cons.mp at' with rfl | at'
  · exact absurd two ((List.pairwise_cons.mp pairs).1 v one x (place_part at_ fit hit').1)
  · exact ⟨u, at', hit'⟩

/-- A range inside a pool does not meet the known ranges. -/
theorem Pool.away_inside {S : Given} {A : Activation} {sp : Word} {l hs : List (Word × Nat)}
    {q : Word × Nat} (pool : Pool G S A sp l hs m) (h : Inside [q] hs) : Away q l :=
  fun u mem x hit hit' => by
    obtain ⟨v, one, two⟩ := h _ (.head _) x hit
    exact pool.away v one u mem x two hit'

/-- A copy of the bytes keeps everything else. -/
theorem CopyStep.of_cut {w : Word} (at_ : c.2.length ≠ 0 → w = Z + BitVec.ofNat 64 off)
    (pairs : ((Z, T) :: W).Pairwise Apart) (part : Inside [(c.1, 24)] W)
    (over : Inside ((Z, T) :: W) ((c.1, 24) :: (w, c.2.length) :: L))
    (fit : off + c.2.length ≤ T) (small : T < 2 ^ 63) (same : ∀ q ∈ L, Same q m heap)
    (kept : ∀ q ∈ K, Same q m heap) (moved : Moved heap Z off c) :
    CopyStep W K Z off c m heap := by
  obtain ⟨apart, -⟩ := List.pairwise_cons.mp pairs
  refine ⟨fun q mem x hit off' => ?_, fun o' n' low x hit => ?_, kept, moved⟩
  · obtain ⟨u, at', hit'⟩ := over q (.tail _ mem) x hit
    rcases List.mem_cons.mp at' with rfl | at'
    · exact absurd hit' off'
    rcases List.mem_cons.mp at' with rfl | at'
    · exact absurd hit (apart q mem x (place_part at_ fit hit').1)
    · exact same u at' x hit'
  · have inZ : Hits (Z, T) x := RV64.Chain.part_slice (by omega) x hit
    obtain ⟨u, at', hit'⟩ := over _ (.head _) x inZ
    rcases List.mem_cons.mp at' with rfl | at'
    · obtain ⟨v, one, two⟩ := part _ (.head _) x hit'
      exact absurd two (apart v one x inZ)
    rcases List.mem_cons.mp at' with rfl | at'
    · exact absurd (place_part at_ fit hit').2
        (parts_apart (n := T) (by omega) (by omega) small (.inl low) x hit)
    · exact same u at' x hit'

end BtcLean.Impl.ISA.RV64.Decode
