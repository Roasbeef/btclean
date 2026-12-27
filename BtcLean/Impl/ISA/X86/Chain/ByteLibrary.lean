import BtcLean.Impl.ISA.CoreThrowImages
import BtcLean.Impl.ISA.LibraryCovers
import BtcLean.Impl.ISA.MemmoveImage
import BtcLean.Impl.ISA.Symbolic.Copies
import BtcLean.Impl.ISA.Symbolic.Solve
import BtcLean.Impl.ISA.X86.SysVEntry
import BtcLean.Impl.ISA.X86.Wide.Call

/-!
  # The byte functions of the C library on x86-64

  Core's compiler emits calls to `memcpy`, `memmove` and `memset` for
  assignments and constructors. Their code stays outside the proof. The
  contract states the caller's duties and the effect. A function may use 4 KiB
  below the return address. It must not be asked to overwrite that address.

  Checked claims:
  * The contract has a reply for every admitted call.
  * `leads_copy`: a call of `memcpy` returns with the bytes of the source at
    the destination.
  * `leads_move`: the same for `memmove`, whose ranges may overlap.
  * `leads_fill`: a call of `memset` returns with the given byte at every
    address of the destination.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Wide

/-- Linked address of memset@plt. -/
def coreAMD64MemsetPLTBase : Word := 0x595d0

/-- The stack that a function may use. The return address is above it. -/
def scratch (s : State) : Word × Nat := (s.regs 4 - 4096#64, 4096)

/-- The destination RDI can be written for RDX bytes and is not on the stack
of the function. -/
def Target (p : Permissions) (s : State) : Prop :=
  Span (writes p) (s.regs 7) (s.regs 2).toNat ∧
    DisjointRead (s.regs 4 - 4096#64) 4104 (s.regs 7) (s.regs 2).toNat

/-- The source RSI can be read for RDX bytes and is not on the stack of the
function. -/
def Source (p : Permissions) (s : State) : Prop :=
  Span (reads p) (s.regs 6) (s.regs 2).toNat ∧
    DisjointRead (s.regs 4 - 4096#64) 4104 (s.regs 6) (s.regs 2).toNat

/-- The destination has the given bytes and RAX is its address. -/
def Written (s t : State) (f : Nat → BitVec 8) : Prop :=
  Changes [(s.regs 7, (s.regs 2).toNat), scratch s] s.mem t.mem ∧
    (∀ i < (s.regs 2).toNat, t.mem (s.regs 7 + BitVec.ofNat 64 i) = f i) ∧ t.regs 0 = s.regs 7

/-- The contract of the three functions, selected by the program counter. -/
def byteLibrary (p : Permissions) : Library where
  ready s := SysVEntry p 4096 s ∧ Target p s ∧
    (s.pc = coreAMD64MemcpyPLTBase ∧ Source p s ∧
        DisjointRead (s.regs 7) (s.regs 2).toNat (s.regs 6) (s.regs 2).toNat ∨
      s.pc = coreAMD64MemmovePLTBase ∧ Source p s ∨ s.pc = coreAMD64MemsetPLTBase)
  reply s t := CoreSha.Back s t ∧
    (s.pc = coreAMD64MemcpyPLTBase ∨ s.pc = coreAMD64MemmovePLTBase →
      Written s t fun i => s.mem (s.regs 6 + BitVec.ofNat 64 i)) ∧
    (s.pc = coreAMD64MemsetPLTBase → Written s t fun _ => (s.regs 6).setWidth 8)

/-- A return with new bytes in one range. -/
private def answer (s : State) (f : Nat → BitVec 8) : State where
  pc := readLE s.mem (s.regs 4) 8
  regs j := if j = 4 then s.regs 4 + 8 else if j = 0 then s.regs 7 else if j = dfSlot then 0
    else s.regs j
  flags := s.flags
  mem x := if (x - s.regs 7).toNat < (s.regs 2).toNat then f (x - s.regs 7).toNat else s.mem x
  fsBase := s.fsBase

private theorem answer_back (s : State) (f : Nat → BitVec 8) : CoreSha.Back s (answer s f) := by
  refine ⟨rfl, rfl, ?_, rfl, ?_⟩
  · intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [answer, State.directionFlag, dfSlot]

private theorem answer_written (s : State) (f : Nat → BitVec 8) : Written s (answer s f) f := by
  refine ⟨fun _ gap => ite_eq_right (Nat.not_lt.mpr (gap _ (.head _))), fun i lt => ?_, rfl⟩
  have at_ : (s.regs 7 + BitVec.ofNat 64 i - s.regs 7).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt.trans (s.regs 2).isLt)]
  dsimp only [answer]
  rw [at_, ite_eq_left lt]

/-- Every admitted call has a reply. -/
theorem byteLibrary_live (p : Permissions) (s : State) : ∃ t,
    (byteLibrary p).reply s t := by
  by_cases fill : s.pc = coreAMD64MemsetPLTBase
  · refine ⟨answer s fun _ => (s.regs 6).setWidth 8, answer_back s _, fun other => ?_,
      fun _ => answer_written s _⟩
    rw [fill] at other
    exact absurd other (by decide)
  · exact ⟨answer s fun i => s.mem (s.regs 6 + BitVec.ofNat 64 i), answer_back s _,
      fun _ => answer_written s _, fun other => absurd other fill⟩

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {n al be : Nat}

private theorem entry (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (pc : Word) : SysVEntry p 4096 ⟨pc, r, f, m, fs⟩ := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  refine ⟨?_, ⟨top.read, link⟩, df, low.read, low.write⟩
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
  omega

private theorem size {x : Word} (count : x = BitVec.ofNat 64 n) (small : n < 2 ^ 64) :
    x.toNat = n := by rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

/-- A call of `memcpy`. -/
theorem leads_copy (cover : lib.Covers (byteLibrary p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (count : r 2 = BitVec.ofNat 64 n) (small : n < 2 ^ 64)
    (src : Shown (reads p) al (r 6, n)) (dst : Owned (reads p) (writes p) be (r 7, n))
    (one : Apart (r 4 - 4096#64, 4104) (r 6, n)) (two : Apart (r 4 - 4096#64, 4104) (r 7, n))
    (gap : Apart (r 7, n) (r 6, n)) :
    Leads p lib ⟨366864#64, r, f, m, fs⟩ (Returned saved ⟨366864#64, r, f, m, fs⟩
      [(r 7, n), (r 4 - 4096#64, 4096)] fun q heap => q 0 = r 7 ∧ Copy m heap (r 7) (r 6) n) := by
  have count := size count small
  obtain ⟨ready, live, allowed⟩ := cover ⟨366864#64, r, f, m, fs⟩
    ⟨entry link df stack top _, ⟨by rw [count]; exact dst.write, by rw [count]; exact two.reads⟩,
      .inl ⟨rfl, ⟨by rw [count]; exact src.read, by rw [count]; exact one.reads⟩,
        by rw [count]; exact gap.reads⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, copied, _⟩ := allowed t reply
  obtain ⟨changes, bytes, result⟩ := copied (.inl rfl)
  simp only [count, scratch] at changes bytes
  exact .of back changes ⟨result, bytes⟩

/-- A call of `memmove`. The two ranges may overlap. -/
theorem leads_move (cover : lib.Covers (byteLibrary p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (count : r 2 = BitVec.ofNat 64 n) (small : n < 2 ^ 64)
    (src : Shown (reads p) al (r 6, n)) (dst : Owned (reads p) (writes p) be (r 7, n))
    (one : Apart (r 4 - 4096#64, 4104) (r 6, n)) (two : Apart (r 4 - 4096#64, 4104) (r 7, n)) :
    Leads p lib ⟨369216#64, r, f, m, fs⟩ (Returned saved ⟨369216#64, r, f, m, fs⟩
      [(r 7, n), (r 4 - 4096#64, 4096)] fun q heap => q 0 = r 7 ∧ Copy m heap (r 7) (r 6) n) := by
  have count := size count small
  obtain ⟨ready, live, allowed⟩ := cover ⟨369216#64, r, f, m, fs⟩
    ⟨entry link df stack top _, ⟨by rw [count]; exact dst.write, by rw [count]; exact two.reads⟩,
      .inr (.inl ⟨rfl, by rw [count]; exact src.read, by rw [count]; exact one.reads⟩)⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, copied, _⟩ := allowed t reply
  obtain ⟨changes, bytes, result⟩ := copied (.inr rfl)
  simp only [count, scratch] at changes bytes
  exact .of back changes ⟨result, bytes⟩

/-- A call of `memset`. -/
theorem leads_fill (cover : lib.Covers (byteLibrary p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (count : r 2 = BitVec.ofNat 64 n) (small : n < 2 ^ 64)
    (dst : Owned (reads p) (writes p) be (r 7, n)) (two : Apart (r 4 - 4096#64, 4104) (r 7, n)) :
    Leads p lib ⟨366032#64, r, f, m, fs⟩ (Returned saved ⟨366032#64, r, f, m, fs⟩
      [(r 7, n), (r 4 - 4096#64, 4096)] fun q heap => q 0 = r 7 ∧
        ∀ i < n, heap (r 7 + BitVec.ofNat 64 i) = (r 6).setWidth 8) := by
  have count := size count small
  obtain ⟨ready, live, allowed⟩ := cover ⟨366032#64, r, f, m, fs⟩
    ⟨entry link df stack top _, ⟨by rw [count]; exact dst.write, by rw [count]; exact two.reads⟩,
      .inr (.inr rfl)⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, _, filled⟩ := allowed t reply
  obtain ⟨changes, bytes, result⟩ := filled rfl
  simp only [count, scratch] at changes bytes
  exact .of back changes ⟨result, bytes⟩

/-- A call of `memset` with the byte zero. -/
theorem leads_clear (cover : lib.Covers (byteLibrary p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (count : r 2 = BitVec.ofNat 64 n)
    (zero : (r 6).setWidth 8 = 0#8) (small : n < 2 ^ 64)
    (dst : Owned (reads p) (writes p) be (r 7, n)) (two : Apart (r 4 - 4096#64, 4104) (r 7, n)) :
    Leads p lib ⟨366032#64, r, f, m, fs⟩ (Returned saved ⟨366032#64, r, f, m, fs⟩
      [(r 7, n), (r 4 - 4096#64, 4096)] fun q heap => q 0 = r 7 ∧ Zeros heap (r 7) n) :=
  (leads_fill cover link df stack top count small dst two).mono fun _ h =>
    { h with out := ⟨h.out.1, fun i lt => (h.out.2 i lt).trans zero⟩ }

end BtcLean.Impl.ISA.X86.Chain
