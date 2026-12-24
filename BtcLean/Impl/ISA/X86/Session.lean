import BtcLean.Impl.ISA.HeapWork
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.Served

/-!
  # What stays fixed during one x86-64 signature check

  The functions of a signature check call each other on one stack. They
  share the code, the library, the stack guard and the memory at the
  start. Every routine theorem takes these facts as one argument.

  Checked claims:
  * The code stays mapped and the guard keeps its value as long as the
    routines change only their own storage.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The facts shared by all routines that run on the stack range `S`
since the memory `base`. -/
structure Session (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (fs : Word) : Prop where
  /-- The library includes the storage functions. -/
  cover : lib.Covers (heapLibrary H)
  /-- The code is mapped. -/
  linked : Linked p base
  /-- The stack can be read. -/
  read : UserSpan p.readable S.1 S.2
  /-- The stack can be written. -/
  write : UserSpan p.writable S.1 S.2
  /-- The stack guard can be read. -/
  tls : UserSpan p.readable (fs + 40#64) 8
  /-- The guard is in use. -/
  guard : H.Owned base (fs + 40#64) 8
  /-- It is not on the stack. -/
  away : Apart S (fs + 40#64, 8)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S r : Word × Nat}
  {base m : Memory} {fs : Word} {mine : List (Word × Nat)} {k : Nat} {permit : Word → Prop}

/-- The code is still mapped. -/
theorem Session.code (h : Session p H lib S base fs) (work : HeapWork H S base m mine k) :
    Linked p m :=
  h.linked.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ h.write

/-- The guard has its old value. -/
theorem Session.canary (h : Session p H lib S base fs) (work : HeapWork H S base m mine k) :
    readLE m (fs + 40#64) 8 = readLE base (fs + 40#64) 8 :=
  work.read h.guard h.away.reads

/-- Part of an accessible range is accessible. -/
theorem span_part (h : UserSpan permit S.1 S.2) (part : Part r S) (small : r.2 < 2 ^ 47) :
    UserSpan permit r.1 r.2 := by
  have each (i : Nat) (lt : i < r.2) := part _ (hits_offset (a := r.1) lt)
  have user (i : Nat) (lt : i < r.2) := h.2 _ (each i lt)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm S.1, BitVec.sub_add_cancel]
    at user
  refine ⟨?_, user⟩
  by_cases none : r.2 = 0
  · have := r.1.isLt
    omega
  · have low := (user 0 (by omega)).1
    simp only [Tokenizer.word, BitVec.toNat_add, BitVec.toNat_ofNat] at low
    omega

/-- The routine may write to its own storage. -/
theorem Session.writable (h : Session p H lib S base fs) (work : HeapWork H S base m mine k)
    (inside : ∃ q ∈ S :: mine, Part r q) (small : r.2 < 2 ^ 47) :
    UserSpan p.writable r.1 r.2 := by
  obtain ⟨q, mem, part⟩ := inside
  rcases List.mem_cons.mp mem with rfl | mem
  · exact span_part h.write part small
  · have use := (work.usable q mem).1
    exact span_part (S := q) ⟨use.1, fun i lt => ⟨(use.2 i lt).1, (use.2 i lt).2.2⟩⟩ part small

/-- It may read it as well. -/
theorem Session.readable (h : Session p H lib S base fs) (work : HeapWork H S base m mine k)
    (inside : ∃ q ∈ S :: mine, Part r q) (small : r.2 < 2 ^ 47) :
    UserSpan p.readable r.1 r.2 := by
  obtain ⟨q, mem, part⟩ := inside
  rcases List.mem_cons.mp mem with rfl | mem
  · exact span_part h.read part small
  · have use := (work.usable q mem).1
    exact span_part (S := q) ⟨use.1, fun i lt => ⟨(use.2 i lt).1, (use.2 i lt).2.1⟩⟩ part small

end BtcLean.Impl.ISA.X86.CheckSig
