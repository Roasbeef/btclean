import BtcLean.Impl.ISA.X86.CacheInsertTurn

/-!
  # The places of the next entry in the insertion on x86-64

  The code stores the second place before the first one. This module counts the
  places that are in the frame already.

  Checked claims:
  * A store of a place adds an index of the table to the frame.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core (Locs)

/-- The places with these numbers are in the frame, and a byte has the number
of moves. -/
structure Hits (size : Nat) (sp : Word) (c : Word) (S : List Nat) (m : Memory) : Prop where
  /-- Each place is an index of the table. -/
  locs : ∀ k ∈ S, k < 8 ∧ (readLE m (sp + (64#64 + word (4 * k))) 4).toNat < size
  /-- The number of moves. -/
  turn : readLE m (sp + 15#64) 1 = c

variable {size k : Nat} {sp c o v : Word} {S : List Nat} {m : Memory}

/-- A store of another place. -/
theorem Hits.push (h : Hits size sp c S m) (few : k < 8) (fresh : k ∉ S)
    (at_ : o = 64#64 + word (4 * k)) (small : v.toNat < size) (bound : size < 2 ^ 31) :
    Hits size sp c (k :: S) (storeLE 4 m (sp + o) v) := by
  subst at_
  refine ⟨fun j mem => ?_, ?_⟩
  · rcases List.mem_cons.mp mem with rfl | mem
    · have := (Locs.nil (size := size) (a := sp + (64#64 + word (4 * j))) (m := m)).push
        (b := sp + (64#64 + word (4 * j))) (v := v) (by decide) (BitVec.add_zero _).symm small bound
        0 (by decide)
      exact ⟨few, by simpa using this⟩
    · have other : j ≠ k := fun eq => fresh (eq ▸ mem)
      have lt := (h.locs j mem).1
      have gap : DisjointRead (sp + (64#64 + word (4 * k))) 4 (sp + (64#64 + word (4 * j))) 4 := by
        refine .atOffsets _ fun i => ?_
        have := i.isLt
        rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [DisjointRead.read_store gap]
      exact h.locs j mem
  · refine (DisjointRead.read_store (.atOffsets _ fun i => ?_) _ _).trans h.turn
    have := i.isLt
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- The store of the number of moves. -/
theorem Hits.count (h : Hits size sp c S m) (value : (v.truncate 8).zeroExtend 64 = o) :
    Hits size sp o S (storeLE 1 m (sp + 15#64) v) := by
  refine ⟨fun j mem => ?_, (StackReads.one ..).trans value⟩
  have lt := (h.locs j mem).1
  refine ⟨lt, ?_⟩
  have gap : DisjointRead (sp + 15#64) 1 (sp + (64#64 + word (4 * j))) 4 := by
    refine .atOffsets _ fun i => ?_
    have := i.isLt
    rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [DisjointRead.read_store gap]
  exact (h.locs j mem).2

/-- With all eight places the frame has the array. -/
theorem Hits.all (h : Hits size sp c S m) (full : ∀ k < 8, k ∈ S) :
    Locs size (sp + 64#64) 8 m := fun k lt => by
  rw [BitVec.add_assoc]
  exact (h.locs k (full k lt)).2

end BtcLean.Impl.ISA.X86.CacheInsert
