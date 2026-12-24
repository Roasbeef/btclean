import BtcLean.Impl.ISA.HeapWork
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.RV64.CoreLinked
import BtcLean.Impl.ISA.RV64.Served

/-!
  # What stays fixed during one signature check of RV64 Core

  The functions of a signature check call each other on one stack. They
  share the code, the library, the stack guard and the memory at the
  start. The code finds the guard through a pointer at a fixed address.
  Every routine theorem takes these facts as one argument.

  Checked claims:
  * The code stays mapped and the guard keeps its value as long as the
    routines change only their own storage.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)

/-- The global offset table entry that points to the stack guard. -/
abbrev guardSlot : Word := 13650584#64

/-- The facts shared by all routines that run on the stack range `S`
since the memory `base`. -/
structure Session (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell : Word) : Prop where
  /-- The library includes the storage functions. -/
  cover : lib.Covers (heapLibrary H)
  /-- The code is mapped. -/
  linked : Linked p base
  /-- The stack can be read. -/
  read : Span p.readable S.1 S.2
  /-- The stack can be written. -/
  write : Span p.writable S.1 S.2
  /-- The pointer to the stack guard can be read. -/
  slotRead : DataAccess p.readable guardSlot 8
  /-- The pointer to the stack guard. -/
  slotValue : readLE base guardSlot 8 = cell
  /-- The pointer is in use. -/
  slotOwned : H.Owned base guardSlot 8
  /-- The pointer is not on the stack. -/
  slotAway : Apart S (guardSlot, 8)
  /-- The stack guard can be read. -/
  tls : DataAccess p.readable cell 8
  /-- The guard is in use. -/
  guard : H.Owned base cell 8
  /-- It is not on the stack. -/
  away : Apart S (cell, 8)
  /-- The last byte of the address space cannot be read. So the end of a
  readable range is an address. -/
  last : ¬ p.readable 18446744073709551615#64

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S r : Word × Nat}
  {base m : Memory} {cell : Word} {mine : List (Word × Nat)} {k : Nat} {permit : Word → Prop}

/-- The end of a readable range does not wrap around. -/
theorem Session.ends (h : Session p H lib S base cell) {a : Word} {n : Nat}
    (read : Span p.readable a n) : a.toNat + n < 2 ^ 64 := by
  have := a.isLt
  have fit := read.1
  by_contra! wraps
  refine h.last ?_
  have at_ := read.2 (n - 1) (by omega)
  rwa [show a + BitVec.ofNat 64 (n - 1) = 18446744073709551615#64 from
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)] at at_

/-- The code is still mapped. -/
theorem Session.code (h : Session p H lib S base cell) (work : HeapWork H S base m mine k) :
    Linked p m :=
  h.linked.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ h.write

/-- The guard has its old value. -/
theorem Session.canary (h : Session p H lib S base cell) (work : HeapWork H S base m mine k) :
    readLE m cell 8 = readLE base cell 8 :=
  work.read h.guard h.away.reads

/-- The pointer to the guard has its old value. -/
theorem Session.slot (h : Session p H lib S base cell) (work : HeapWork H S base m mine k) :
    readLE m guardSlot 8 = cell :=
  (work.read h.slotOwned h.slotAway.reads).trans h.slotValue

/-- Part of an accessible range is accessible. An address without access
rules out a range that wraps around. -/
theorem span_part (h : Span permit S.1 S.2) (part : Part r S) (gap : ∃ x, ¬ permit x) :
    Span permit r.1 r.2 := by
  have each (i : Nat) (lt : i < r.2) := h.2 _ (part _ (hits_offset (a := r.1) lt))
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm S.1, BitVec.sub_add_cancel]
    at each
  refine ⟨?_, each⟩
  by_contra! wraps
  obtain ⟨x, closed⟩ := gap
  have low := h.1
  have first := r.1.isLt
  have last : (r.1 + Tokenizer.word (2 ^ 64 - 1 - r.1.toNat) - S.1).toNat < S.2 :=
    part _ (hits_offset (a := r.1) (show 2 ^ 64 - 1 - r.1.toNat < r.2 by omega))
  have next : (r.1 + Tokenizer.word (2 ^ 64 - r.1.toNat) - S.1).toNat < S.2 :=
    part _ (hits_offset (a := r.1) (show 2 ^ 64 - r.1.toNat < r.2 by omega))
  refine closed ?_
  have all : S.1.toNat = 0 ∧ S.2 = 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, Tokenizer.word, BitVec.toNat_ofNat] at last next
    omega
  have at_ := h.2 x.toNat (by omega)
  rwa [show S.1 = 0 from BitVec.eq_of_toNat_eq all.1, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    show (0 : Word) + x = x from BitVec.zero_add x] at at_

set_option maxRecDepth 65536 in
/-- Code cannot be written, so some address is not writable. -/
theorem Session.gap (h : Session p H lib S base cell) : ∃ x, ¬ p.writable x :=
  ⟨_, p.protectedCode _ ((h.linked .shaReset).2.2.2 0 (by decide))⟩

/-- Data access on a range is access of both kinds. -/
theorem data_span {a : Word} {n : Nat} (read : Span p.readable a n) (write : Span p.writable a n) :
    Span (Data p) a n := ⟨read.1, fun i lt => ⟨read.2 i lt, write.2 i lt⟩⟩

/-- The routine may use its own storage. -/
theorem Session.usable (h : Session p H lib S base cell) (work : HeapWork H S base m mine k)
    (inside : ∃ q ∈ S :: mine, Part r q) : Span (Data p) r.1 r.2 := by
  obtain ⟨q, mem, part⟩ := inside
  refine span_part ?_ part (h.gap.imp fun _ no yes => no yes.2)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact data_span h.read h.write
  · exact (work.usable q mem).1

/-- The routine may write to its own storage. -/
theorem Session.writable (h : Session p H lib S base cell) (work : HeapWork H S base m mine k)
    (inside : ∃ q ∈ S :: mine, Part r q) : Span p.writable r.1 r.2 :=
  let use := h.usable work inside
  ⟨use.1, fun i lt => (use.2 i lt).2⟩

/-- It may read it as well. -/
theorem Session.readable (h : Session p H lib S base cell) (work : HeapWork H S base m mine k)
    (inside : ∃ q ∈ S :: mine, Part r q) : Span p.readable r.1 r.2 :=
  let use := h.usable work inside
  ⟨use.1, fun i lt => (use.2 i lt).1⟩

/-- Every part of the stack can be used. -/
theorem Session.stack (h : Session p H lib S base cell) (part : Part r S) :
    Span p.readable r.1 r.2 ∧ Span p.writable r.1 r.2 :=
  have use := span_part (data_span h.read h.write) part (h.gap.imp fun _ no yes => no yes.2)
  ⟨⟨use.1, fun i lt => (use.2 i lt).1⟩, ⟨use.1, fun i lt => (use.2 i lt).2⟩⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
