import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The aligned forms of the allocator functions on x86-64

The memory pool of a coin cache calls `operator new` and `operator delete` with an alignment of
eight bytes. The code of these forms stays outside the proof, like that of the forms without an
alignment. The C library treats such a request like one to `malloc`, so the answer has the same
form as an answer of `malloc`.

Checked claims:

* `leads_newAligned`: a call of `operator new` returns a new block.
* `leads_deleteAligned`: a call of `operator delete` takes a block back.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m : Memory}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- Linked address of `operator new(unsigned long, std::align_val_t)`. -/
def coreAMD64NewAlignedBase : Word := 0xaff700

/-- Linked address of `operator delete(void*, std::align_val_t)`. -/
def coreAMD64DeleteAlignedBase : Word := 0xafdb20

/-- The contract of both functions. RDI is the size of the new block or the address of the old
one, and RSI is the alignment. -/
def alignedLibrary (H : Heap (Data p)) : Library where
  ready s := SysVEntry p 4096 s ∧ s.regs 6 = 8#64 ∧
    (s.pc = coreAMD64NewAlignedBase ∧ 0 < (s.regs 7).toNat ∧ (s.regs 7).toNat ≤ largeLimit ∧
      (∃ k, H.room s.mem (k + units (s.regs 7).toNat)) ∨
    s.pc = coreAMD64DeleteAlignedBase ∧ ∃ n, H.block s.mem (s.regs 7) n)
  reply s t := Back s t ∧
    (s.pc = coreAMD64NewAlignedBase →
      H.Grant (heapScratch s) s.mem t.mem (s.regs 7).toNat (t.regs 0)) ∧
    (s.pc = coreAMD64DeleteAlignedBase → ∀ n, H.block s.mem (s.regs 7) n →
      H.Release (heapScratch s) s.mem t.mem (s.regs 7) n)

private theorem aligned_entry (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (pc : Word) : SysVEntry p 4096 ⟨pc, r, f, m, fs⟩ := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  refine ⟨?_, ⟨top.read, link⟩, df, low.read, low.write⟩
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
  omega

/-- A call of `operator new` with an alignment of eight bytes. -/
theorem leads_newAligned (cover : lib.Covers (alignedLibrary (native H)))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (size : r 7 = BitVec.ofNat 64 n) (align : r 6 = 8#64)
    (some : 0 < n) (small : n ≤ largeLimit) (room : ∃ k, H.room m (k + units n)) :
    Leads p lib ⟨11532032#64, r, f, m, fs⟩ (Handed H ⟨11532032#64, r, f, m, fs⟩
      [(r 4 - 4096#64, 4096)] fun q heap => H.Grant [(r 4 - 4096#64, 4096)] m heap n (q 0)) := by
  have count : (r 7).toNat = n := by
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold largeLimit at small; omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨11532032#64, r, f, m, fs⟩
    ⟨aligned_entry link df stack top _, align, .inl ⟨rfl, by
      change 0 < (r 7).toNat ∧ (r 7).toNat ≤ largeLimit ∧ ∃ k, H.room m (k + units (r 7).toNat)
      rw [count]
      exact ⟨some, small, room⟩⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect, -⟩ := allowed t reply
  have grant : (native H).Grant [(r 4 - 4096#64, 4096)] m t.mem (r 7).toNat (t.regs 0) :=
    effect rfl
  rw [count] at grant
  obtain ⟨fresh, aligned, nonzero, fits, kept, taken, live, blocks, room⟩ := grant
  have grant : H.Grant [(r 4 - 4096#64, 4096)] m t.mem n (t.regs 0) :=
    ⟨fresh, aligned, nonzero, fits, kept, taken, live, blocks, room⟩
  exact ⟨back, grant.keeps, grant⟩

/-- A call of `operator delete` with an alignment of eight bytes. -/
theorem leads_deleteAligned (cover : lib.Covers (alignedLibrary (native H)))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (align : r 6 = 8#64) (block : H.block m (r 7) n) :
    Leads p lib ⟨11524896#64, r, f, m, fs⟩ (Handed H ⟨11524896#64, r, f, m, fs⟩
      [(r 7, n), (r 4 - 4096#64, 4096)]
      fun _ heap => H.Release [(r 4 - 4096#64, 4096)] m heap (r 7) n) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨11524896#64, r, f, m, fs⟩
    ⟨aligned_entry link df stack top _, align, .inr ⟨rfl, n, block⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, -, effect⟩ := allowed t reply
  have release : (native H).Release [(r 4 - 4096#64, 4096)] m t.mem (r 7) n := effect rfl n block
  have release : H.Release [(r 4 - 4096#64, 4096)] m t.mem (r 7) n :=
    ⟨release.kept, release.taken, release.blocks, release.room⟩
  exact ⟨back, release.keeps, release⟩

end BtcLean.Impl.ISA.X86.Chain
