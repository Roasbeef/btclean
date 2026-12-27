import BtcLean.Impl.ISA.GoAssert

/-!
  # A bump allocator with its records

  The proofs about btcd's opcodes assume a view of the Go heap. This module
  describes a simple allocator that gives such a view. It hands out words from
  one arena and never takes them back. Its records are one counter, the cells of
  a type assertion with two sites, their common cache and one method table.
  Behind the arena there may be a gap for objects that several goroutines share.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The addresses of the allocator for the assertion `C`. The five records and
the arena follow each other with gaps, so no table can cover two records. -/
structure GoBump (C : GoAssert) where
  /-- The cell of the first site. -/
  first : Word
  /-- The cell of the second site. -/
  last : Word
  /-- The word that counts the words in use. -/
  slot : Word
  /-- The assertion cache. It has a mask and one entry of two words. -/
  cache : Word
  /-- The method table. -/
  table : Word
  /-- The first address of the arena. -/
  low : Nat
  /-- The number of words in the arena. -/
  size : Nat
  /-- The number of bytes behind the arena that no routine relies on. -/
  gap : Nat := 0
  /-- The lowest address of the stack. -/
  floor : Nat
  /-- The assertion has these two sites. -/
  cells : C.cells = [first, last]
  /-- The records are aligned. -/
  aligned : (first.toNat % 8 = 0 ∧ last.toNat % 8 = 0) ∧ cache.toNat % 8 = 0 ∧
    table.toNat % 8 = 0 ∧ low % 8 = 0
  /-- The records lie below the arena. -/
  order : first.toNat + 8 < last.toNat ∧ last.toNat + 8 < slot.toNat ∧
    slot.toNat + 8 < cache.toNat ∧
    cache.toNat + 24 < table.toNat ∧ table.toNat + 32 ≤ low
  /-- The arena and the gap lie below the stack. -/
  stop : low + 8 * size + gap ≤ floor ∧ floor < 2 ^ 64
  /-- The hash functions of the program set a byte of the current goroutine. -/
  marks : Prop := False
  /-- The goroutine that runs the hash functions. -/
  routine : Word → Prop := fun _ => True

namespace GoBump

variable {C : GoAssert} {A : GoBump C}

/-- The addresses of the five records. -/
def Record (A : GoBump C) (x : Word) : Prop :=
  A.first.toNat ≤ x.toNat ∧ x.toNat < A.first.toNat + 8 ∨
    A.last.toNat ≤ x.toNat ∧ x.toNat < A.last.toNat + 8 ∨
    A.slot.toNat ≤ x.toNat ∧ x.toNat < A.slot.toNat + 8 ∨
    A.cache.toNat ≤ x.toNat ∧ x.toNat < A.cache.toNat + 24 ∨
    A.table.toNat ≤ x.toNat ∧ x.toNat < A.table.toNat + 32

/-- The number of words in use. -/
def used (A : GoBump C) (m : Memory) : Nat := min A.size (readLE m A.slot 8).toNat

/-- The view of the allocator. Everything outside the free part of the arena and
the gap is in use. -/
def heap (A : GoBump C) : GoHeap where
  records := A.Record
  live m x := x.toNat < A.low + 8 * A.used m ∨ A.low + 8 * A.size + A.gap ≤ x.toNat
  room m := 8 * (A.size - A.used m)
  charge n := 8 * ((n + 7) / 8)
  floor := A.floor
  marks := A.marks
  routine := A.routine
  self m x h := by
    left
    have := A.order
    unfold Record at h
    omega
  nil m := by
    left
    have := A.order
    simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat]
    omega
  view m out same := by
    have read : readLE out A.slot 8 = readLE m A.slot 8 := by
      refine GoAssert.read_same (H := ⟨A.Record, fun _ _ => True, fun _ => 0, id, 0,
        fun _ _ _ => trivial, fun _ => trivial, fun _ _ _ => ⟨rfl, rfl⟩, False,
        fun _ => True⟩) same
        ⟨by have := A.order; have := A.stop; omega, fun i hi => ?_⟩
      have := A.order
      have := A.stop
      change A.Record _
      simp only [Record, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [used, read, and_self]

end GoBump

end BtcLean.Impl.ISA
