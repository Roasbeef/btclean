import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkSpace

/-!
# The words with links of a hash table

The word at `l` leads to the first node, and the first word of a node leads to the next one. The
array at `b` has a word for each bucket. This module says that these words do not overlap and that
the program may use them. It does not depend on the size of the nodes or on the table object.

Checked claims:

* `LinkZone.away`, `LinkZone.between`: the word of a bucket is apart from the words with links
  and from the words of the other buckets.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The word `l`, the array at `b` with `n` words and the nodes `ks`. -/
structure LinkZone (p : Permissions) (l b : Word) (n : Nat) (ks : List Word) : Prop where
  /-- The program may use the words with links. -/
  own : ∀ y ∈ l :: ks, Owned p.readable p.writable 8 (y, 8)
  /-- None of them is at the address zero. -/
  live : ∀ y ∈ l :: ks, y ≠ 0#64
  /-- The array. -/
  array : Owned p.readable p.writable 8 (b, 8 * n)
  /-- There is a bucket. -/
  some : 0 < n
  /-- The number of buckets has a bound. -/
  few : n ≤ 2 ^ 25
  /-- The words with links are apart from the array. -/
  off : ∀ y ∈ l :: ks, Apart (y, 8) (b, 8 * n)
  /-- They are apart from each other. -/
  apart : (l :: ks).Pairwise fun y z => Apart (y, 8) (z, 8)

variable {p : Permissions} {l b y z : Word} {n i j : Nat} {ks hs : List Word}

/-- The words with links have different addresses. -/
theorem LinkZone.once (zone : LinkZone p l b n ks) : (l :: ks).Nodup :=
  zone.apart.imp fun gap => apart_ne gap (by decide) (by decide)

/-- Two words with links are apart. -/
theorem LinkZone.two (zone : LinkZone p l b n ks) (one : y ∈ l :: ks) (two : z ∈ l :: ks)
    (ne : y ≠ z) : Apart (y, 8) (z, 8) := by
  have : Std.Symm fun y z : Word => Apart (y, 8) (z, 8) := ⟨fun _ _ gap => gap.symm⟩
  exact zone.apart.forall one two ne

/-- The program may use the word of a bucket. -/
theorem LinkZone.place (zone : LinkZone p l b n ks) (lt : i < n) :
    Owned p.readable p.writable 8 (b + BitVec.ofNat 64 (8 * i), 8) :=
  have few := zone.few
  ⟨shown_word zone.array.toShown lt, zone.array.write.field _ 8 (by omega)⟩

/-- A word with a link is apart from the word of a bucket. -/
theorem LinkZone.away (zone : LinkZone p l b n ks) (mem : y ∈ l :: ks) (lt : i < n) :
    Apart (y, 8) (b + BitVec.ofNat 64 (8 * i), 8) :=
  have few := zone.few
  (zone.off y mem).mono_right (part_slice (by omega))

/-- The words of two buckets are apart. -/
theorem LinkZone.between (zone : LinkZone p l b n ks) (ne : i ≠ j) (lt : i < n) (lt' : j < n) :
    Apart (b + BitVec.ofNat 64 (8 * i), 8) (b + BitVec.ofNat 64 (8 * j), 8) := by
  have few := zone.few
  rcases Nat.lt_or_gt_of_ne ne with less | less
  · exact (slice_apart (by omega) (by omega)).symm
  · exact slice_apart (by omega) (by omega)

/-- Fewer nodes in another order. -/
theorem LinkZone.fewer (zone : LinkZone p l b n ks) (once : hs.Nodup)
    (inside : ∀ y ∈ hs, y ∈ ks) : LinkZone p l b n hs := by
  have mem (y : Word) (at_ : y ∈ l :: hs) : y ∈ l :: ks := by
    rcases List.mem_cons.mp at_ with rfl | at_
    · exact .head _
    · exact .tail _ (inside y at_)
  have all : (l :: hs).Nodup := List.nodup_cons.mpr
    ⟨fun at_ => (List.nodup_cons.mp zone.once).1 (inside l at_), once⟩
  refine ⟨fun y at_ => zone.own y (mem y at_), fun y at_ => zone.live y (mem y at_), zone.array,
    zone.some, zone.few, fun y at_ => zone.off y (mem y at_), ?_⟩
  exact all.imp_of_mem fun one two ne => zone.two (mem _ one) (mem _ two) ne

end BtcLean.Impl.ISA.RV64.Chain
