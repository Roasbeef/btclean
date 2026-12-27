import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.Remainder
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt

/-!
  # The places of the links of a header table on RV64

  Checked claims:
  * `nodup_parts`: the nodes and the word that leads to them have different
    addresses.
  * `LinkSpace.off`, `LinkSpace.high`, `LinkSpace.apart_links`: the words with links are
    apart from the array, the stack and each other.
  * `LinkSpace.place`, `LinkSpace.away`, `LinkSpace.between`: the program may use the word of a
    bucket, and it is apart from the words with links and from the other buckets.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The object at `h`, the array at `b` with `n` words and the nodes `ks`. -/
structure LinkSpace (p : Permissions) (h b : Word) (n : Nat) (ks : List Word)
    (r : Nat → Word) : Prop where
  /-- Nothing is mapped at the null address. -/
  null : ¬p.readable 0#64
  /-- The object. -/
  object : Owned p.readable p.writable 8 (h, 56)
  /-- The array. -/
  array : Owned p.readable p.writable 8 (b, 8 * n)
  /-- There is a bucket. -/
  some : 0 < n
  /-- The number of buckets has a bound. -/
  few : n ≤ 2 ^ 25
  /-- The links of the nodes. -/
  links : ∀ x ∈ ks, Owned p.readable p.writable 8 (x, 8)
  /-- The parts do not overlap. -/
  apart : (tableParts h b n ks).Pairwise Apart
  /-- They are not on the stack. -/
  gap : ∀ q ∈ tableParts h b n ks, Apart (r 2 - 4160#64, 4160) q

variable {p : Permissions} {h b : Word} {n : Nat} {ks : List Word} {r : Nat → Word}

/-- Ranges that are apart have different starts. -/
theorem apart_ne {a c : Word} {j k : Nat} (gap : Apart (a, j) (c, k)) (one : 0 < j) (two : 0 < k) :
    a ≠ c := by
  rintro rfl
  refine gap a ?_ ?_ <;> simpa [Hits] using ‹_›

/-- The nodes and the word that leads to them have different addresses. -/
theorem nodup_parts (apart : (tableParts h b n ks).Pairwise Apart) :
    ((h + 16#64) :: ks).Nodup := by
  obtain ⟨first, _, rest⟩ := by
    simpa only [tableParts, List.pairwise_cons] using apart
  refine List.nodup_cons.mpr ⟨fun mem => ?_, ?_⟩
  · have gap := first (h + 16#64, 200) (by simp [mem])
    refine apart_ne (gap.mono (r := (h + 16#64, 8)) (by region)) (by decide) (by decide) rfl
  · rw [List.pairwise_map] at rest
    exact rest.imp fun gap => apart_ne gap (by decide) (by decide)

/-- The program may use a word with a link. -/
theorem LinkSpace.own (site : LinkSpace p h b n ks r) {y : Word}
    (mem : y ∈ (h + 16#64) :: ks) : Owned p.readable p.writable 8 (y, 8) := by
  have object := site.object
  rcases List.mem_cons.mp mem with rfl | mem
  · region
  · exact site.links y mem

/-- A word with a link is apart from the array. -/
theorem LinkSpace.off (site : LinkSpace p h b n ks r) {y : Word}
    (mem : y ∈ (h + 16#64) :: ks) : Apart (y, 8) (b, 8 * n) := by
  obtain ⟨first, second, _⟩ := by
    simpa only [tableParts, List.pairwise_cons] using site.apart
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (first (b, 8 * n) (.head _)).mono (by region)
  · exact ((second (y, 200) (List.mem_map_of_mem mem)).mono_right (by region)).symm

/-- A word with a link is not on the stack. -/
theorem LinkSpace.high (site : LinkSpace p h b n ks r) {y : Word}
    (mem : y ∈ (h + 16#64) :: ks) : Apart (r 2 - 4160#64, 4160) (y, 8) := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (site.gap (h, 48) (by simp [tableParts])).mono_right (by region)
  · exact (site.gap (y, 200) (by simp [tableParts, mem])).mono_right (by region)

/-- Two words with links are apart. -/
theorem LinkSpace.apart_links (site : LinkSpace p h b n ks r) {y z : Word}
    (one : y ∈ (h + 16#64) :: ks) (two : z ∈ (h + 16#64) :: ks) (ne : y ≠ z) :
    Apart (y, 8) (z, 8) := by
  obtain ⟨first, _, rest⟩ := by
    simpa only [tableParts, List.pairwise_cons] using site.apart
  have object (x : Word) (mem : x ∈ ks) : Apart (h + 16#64, 8) (x, 8) :=
    ((first (x, 200) (by simp [mem])).mono (r := (h + 16#64, 8)) (by region)).mono_right
      (by region)
  rcases List.mem_cons.mp one with rfl | one <;> rcases List.mem_cons.mp two with rfl | two
  · exact absurd rfl ne
  · exact object z two
  · exact (object y one).symm
  · have : Std.Symm fun x y : Word => Apart (x, 200) (y, 200) := ⟨fun _ _ gap => gap.symm⟩
    exact (((List.pairwise_map.mp rest).forall one two ne).mono (r := (y, 8))
      (by region)).mono_right (by region)

/-- A word with a link is not at the address zero. -/
theorem LinkSpace.live (site : LinkSpace p h b n ks r) {y : Word}
    (mem : y ∈ (h + 16#64) :: ks) : y ≠ 0#64 := fun zero =>
  site.null (by have := (site.own mem).read.2 0 (Nat.zero_lt_succ 7); rwa [zero] at this)

/-- The program may use the word of a bucket. -/
theorem LinkSpace.place (site : LinkSpace p h b n ks r) {i : Nat} (lt : i < n) :
    Owned p.readable p.writable 8 (b + BitVec.ofNat 64 (8 * i), 8) :=
  have few := site.few
  ⟨shown_word site.array.toShown lt, site.array.write.field _ 8 (by omega)⟩

/-- A word with a link is apart from the word of a bucket. -/
theorem LinkSpace.away (site : LinkSpace p h b n ks r) {y : Word} {i : Nat}
    (mem : y ∈ (h + 16#64) :: ks) (lt : i < n) :
    Apart (y, 8) (b + BitVec.ofNat 64 (8 * i), 8) :=
  have few := site.few
  (site.off mem).mono_right (part_slice (by omega))

/-- The words of two buckets are apart. -/
theorem LinkSpace.between (site : LinkSpace p h b n ks r) {i j : Nat} (ne : i ≠ j)
    (lt : i < n) (lt' : j < n) :
    Apart (b + BitVec.ofNat 64 (8 * i), 8) (b + BitVec.ofNat 64 (8 * j), 8) := by
  have few := site.few
  rcases Nat.lt_or_gt_of_ne ne with less | less
  · exact (slice_apart (by omega) (by omega)).symm
  · exact slice_apart (by omega) (by omega)

end BtcLean.Impl.ISA.RV64.Chain
