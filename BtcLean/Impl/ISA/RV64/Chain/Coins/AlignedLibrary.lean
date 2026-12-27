import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# The aligned forms of the allocator functions on RV64

The memory pool of a coin cache calls `operator new` and `operator delete` with an alignment of
eight bytes. The code of these forms stays outside the proof, like that of the forms without an
alignment. The C library treats such a request like one to `malloc`, so the answer has the same
form as an answer of `malloc`.

Checked claims:

* `leads_newAligned`: a call of `operator new` returns a new block.
* `leads_deleteAligned`: a call of `operator delete` takes a block back.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry Data heapScratch)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}
  {n : Nat}

/-- Linked address of `operator new(unsigned long, std::align_val_t)`. -/
def coreRV64NewAlignedBase : Word := 0x85875e

/-- Linked address of `operator delete(void*, std::align_val_t)`. -/
def coreRV64DeleteAlignedBase : Word := 0x8571f2

/-- The contract of both functions. A0 is the size of the new block or the address of the old
one, and A1 is the alignment. -/
def alignedLibrary (H : Heap (Data p)) : Library where
  ready s := AbiEntry p 4096 s ∧ s.regs 11 = 8#64 ∧
    (s.pc = coreRV64NewAlignedBase ∧ 0 < (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ largeLimit ∧
      (∃ k, H.room s.mem (k + units (s.regs 10).toNat)) ∨
    s.pc = coreRV64DeleteAlignedBase ∧ ∃ n, H.block s.mem (s.regs 10) n)
  reply s t := Back s t ∧
    (s.pc = coreRV64NewAlignedBase →
      H.Grant (heapScratch s) s.mem t.mem (s.regs 10).toNat (t.regs 10)) ∧
    (s.pc = coreRV64DeleteAlignedBase → ∀ n, H.block s.mem (s.regs 10) n →
      H.Release (heapScratch s) s.mem t.mem (s.regs 10) n)

/-- A call of `operator new` with an alignment of eight bytes. -/
theorem leads_newAligned (cover : lib.Covers (alignedLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (size : r 10 = BitVec.ofNat 64 n) (align : r 11 = 8#64) (some : 0 < n) (small : n ≤ largeLimit)
    (room : ∃ k, H.room m (k + units n)) :
    Leads p lib ⟨8750942#64, r, m⟩ (Handed H ⟨8750942#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q heap => H.Grant [(r 2 - 4096#64, 4096)] m heap n (q 10)) := by
  have count : (r 10).toNat = n := by
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold largeLimit at small; omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨8750942#64, r, m⟩ ⟨abi_entry link stack _, align, .inl
    ⟨rfl, by simp only [count]; exact ⟨some, small, room⟩⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect, -⟩ := allowed t reply
  have grant : H.Grant [(r 2 - 4096#64, 4096)] m t.mem (r 10).toNat (t.regs 10) := effect rfl
  rw [count] at grant
  exact ⟨back, grant.keeps, grant⟩

/-- A call of `operator delete` with an alignment of eight bytes. -/
theorem leads_deleteAligned (cover : lib.Covers (alignedLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (align : r 11 = 8#64)
    (block : H.block m (r 10) n) :
    Leads p lib ⟨8745458#64, r, m⟩ (Handed H ⟨8745458#64, r, m⟩
      [(r 10, n), (r 2 - 4096#64, 4096)]
      fun _ heap => H.Release [(r 2 - 4096#64, 4096)] m heap (r 10) n) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨8745458#64, r, m⟩ ⟨abi_entry link stack _, align, .inr
    ⟨rfl, n, block⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, -, effect⟩ := allowed t reply
  have release : H.Release [(r 2 - 4096#64, 4096)] m t.mem (r 10) n := effect rfl n block
  exact ⟨back, release.keeps, release⟩

end BtcLean.Impl.ISA.RV64.Chain
