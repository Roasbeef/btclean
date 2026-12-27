import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.RV64.CoreHeapLibrary
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # The byte functions of the C library on RV64

  Core's compiler emits calls to `memcpy` and `memset` for assignments and
  constructors. Their code stays outside the proof. The contract states the
  caller's duties and the effect. A function may use 4 KiB below the stack
  pointer.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_copy`: a call of `memcpy` returns with the bytes of the source at
    the destination.
  * `leads_fill`: a call of `memset` returns with the given byte at every
    address of the destination.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (AbiEntry Copying Copied heapScratch)
open Wide

/-- Linked address of memset@plt. -/
def coreRV64MemsetPLTBase : Word := 0x60ea0

/-- The destination of a fill can be written and is not on the stack of the
function. A0 is the destination, A1 the byte and A2 the size. -/
def Filling (p : Permissions) (s : State) : Prop :=
  Span p.writable (s.regs 10) (s.regs 12).toNat ∧
    DisjointRead (s.regs 2 - 4096) 4096 (s.regs 10) (s.regs 12).toNat

/-- Every byte has the given value and A0 is the destination. -/
def Filled (s t : State) : Prop :=
  Changes ((s.regs 10, (s.regs 12).toNat) :: heapScratch s) s.mem t.mem ∧
    (∀ i < (s.regs 12).toNat, t.mem (s.regs 10 + word i) = (s.regs 11).setWidth 8) ∧
    t.regs 10 = s.regs 10

/-- The contract of the two functions, selected by the program counter. -/
def byteLibrary (p : Permissions) : Library where
  ready s := AbiEntry p 4096 s ∧
    (s.pc = coreRV64MemcpyPLTBase ∧ Copying p s ∧
        DisjointRead (s.regs 10) (s.regs 12).toNat (s.regs 11) (s.regs 12).toNat ∨
      s.pc = coreRV64MemsetPLTBase ∧ Filling p s)
  reply s t := CoreSha.Back s t ∧ (s.pc = coreRV64MemcpyPLTBase → Copied s t) ∧
    (s.pc = coreRV64MemsetPLTBase → Filled s t)

/-- A memory with new bytes in one range. -/
private def patched (m : Memory) (a : Word) (n : Nat) (f : Nat → BitVec 8) : Memory :=
  fun x => if (x - a).toNat < n then f (x - a).toNat else m x

private theorem patched_outside (m : Memory) (a : Word) (n : Nat) (f : Nat → BitVec 8)
    {rs : List (Word × Nat)} : Changes ((a, n) :: rs) m (patched m a n f) := fun _ gap =>
  ite_eq_right (Nat.not_lt.mpr (gap (a, n) (.head _)))

private theorem patched_inside (m : Memory) (a : Word) {n i : Nat} (f : Nat → BitVec 8)
    (lt : i < n) (small : n ≤ 2 ^ 64) : patched m a n f (a + word i) = f i := by
  have at_ : (a + word i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt small)]
  rw [patched, at_, ite_eq_left lt]

/-- Every admitted call has a reply. -/
theorem byteLibrary_live (p : Permissions) (s : State) (h : (byteLibrary p).ready s) :
    ∃ t, (byteLibrary p).reply s t := by
  have small : (s.regs 12).toNat ≤ 2 ^ 64 := Nat.le_of_lt (s.regs 12).isLt
  let answer (f : Nat → BitVec 8) : State :=
    ⟨s.regs 1, s.regs, patched s.mem (s.regs 10) (s.regs 12).toNat f⟩
  have back (f) : CoreSha.Back s (answer f) := ⟨rfl, rfl, fun _ _ => rfl⟩
  rcases h.2 with ⟨at_, _⟩ | ⟨at_, _⟩
  · let f (i : Nat) := s.mem (s.regs 11 + word i)
    refine ⟨answer f, back f, fun _ => ⟨patched_outside _ _ _ f, fun i lt =>
      patched_inside _ _ f lt small, rfl⟩, fun other => ?_⟩
    rw [at_] at other
    exact absurd other (by decide)
  · let f (_ : Nat) := (s.regs 11).setWidth 8
    refine ⟨answer f, back f, fun other => ?_, fun _ => ⟨patched_outside _ _ _ f, fun i lt =>
      patched_inside _ _ f lt small, rfl⟩⟩
    rw [at_] at other
    exact absurd other (by decide)

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {n al be : Nat}

private theorem entry (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (pc : Word) :
    AbiEntry p 4096 ⟨pc, r, m⟩ := by
  refine ⟨?_, link, stack.read, stack.write⟩
  have := stack.aligned
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
  omega

/-- A call of `memcpy`. -/
theorem leads_copy (cover : lib.Covers (byteLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (size : r 12 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 64) (src : Shown p.readable al (r 11, n))
    (dst : Owned p.readable p.writable be (r 10, n)) (one : Apart (r 2 - 4096#64, 4096) (r 11, n))
    (two : Apart (r 2 - 4096#64, 4096) (r 10, n)) (gap : Apart (r 10, n) (r 11, n)) :
    Leads p lib ⟨396640#64, r, m⟩ (Returned ⟨396640#64, r, m⟩ [(r 10, n), (r 2 - 4096#64, 4096)]
      fun q heap => q 10 = r 10 ∧ Copy m heap (r 10) (r 11) n) := by
  have count : (r 12).toNat = n := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  obtain ⟨ready, live, allowed⟩ := cover ⟨396640#64, r, m⟩ ⟨entry link stack _, .inl ⟨rfl, by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp only [count]
    · exact src.read
    · exact dst.write
    · exact one.reads
    · exact two.reads
    · exact gap.reads⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, copied, _⟩ := allowed t reply
  obtain ⟨changes, bytes, result⟩ := copied rfl
  simp only [count, heapScratch] at changes bytes
  exact ⟨back, changes, result, bytes⟩

/-- A call of `memset`. -/
theorem leads_fill (cover : lib.Covers (byteLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (size : r 12 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 64) (dst : Owned p.readable p.writable be (r 10, n))
    (gap : Apart (r 2 - 4096#64, 4096) (r 10, n)) :
    Leads p lib ⟨396960#64, r, m⟩ (Returned ⟨396960#64, r, m⟩ [(r 10, n), (r 2 - 4096#64, 4096)]
      fun q heap => q 10 = r 10 ∧
        ∀ i < n, heap (r 10 + BitVec.ofNat 64 i) = (r 11).setWidth 8) := by
  have count : (r 12).toNat = n := by rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  obtain ⟨ready, live, allowed⟩ := cover ⟨396960#64, r, m⟩ ⟨entry link stack _, .inr ⟨rfl, by
    refine ⟨?_, ?_⟩ <;> simp only [count]
    · exact dst.write
    · exact gap.reads⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, _, filled⟩ := allowed t reply
  obtain ⟨changes, bytes, result⟩ := filled rfl
  simp only [count, heapScratch] at changes bytes
  exact ⟨back, changes, result, bytes⟩

/-- A call of `memset` with the byte zero. -/
theorem leads_clear (cover : lib.Covers (byteLibrary p)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (size : r 12 = BitVec.ofNat 64 n)
    (zero : r 11 = 0#64) (small : n < 2 ^ 64) (dst : Owned p.readable p.writable be (r 10, n))
    (gap : Apart (r 2 - 4096#64, 4096) (r 10, n)) :
    Leads p lib ⟨396960#64, r, m⟩ (Returned ⟨396960#64, r, m⟩ [(r 10, n), (r 2 - 4096#64, 4096)]
      fun q heap => q 10 = r 10 ∧ Zeros heap (r 10) n) :=
  (leads_fill cover link stack size small dst gap).mono fun _ h =>
    ⟨h.toBack, h.changes, h.out.1, fun i lt => (h.out.2 i lt).trans (by rw [zero]; rfl)⟩

end BtcLean.Impl.ISA.RV64.Chain
