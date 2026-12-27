import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The C allocator calls of Core's block validation on x86-64

  Scripts keep long contents in blocks of `malloc`. The contracts are those of
  `operator new` and `operator delete` in another form.

  Checked claims:
  * `leads_malloc`: `malloc` returns a new block.
  * `leads_free`: `free` takes a block back.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m : Memory}
  {r : Nat → Word} {f : Flags} {n : Nat}

/-- The conditions of the calling convention. -/
private theorem entry (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (pc : Word) : SysVEntry p 4096 ⟨pc, r, f, m, fs⟩ := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  refine ⟨?_, ⟨top.read, link⟩, df, low.read, low.write⟩
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
  omega

/-- A call of `malloc`. -/
theorem leads_malloc (cover : lib.Covers (heapLibrary (native H)))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (size : r 7 = BitVec.ofNat 64 n) (some : 0 < n)
    (small : n ≤ largeLimit) (room : ∃ k, H.room m (k + units n)) :
    Leads p lib ⟨370136#64, r, f, m, fs⟩ (Handed H ⟨370136#64, r, f, m, fs⟩
      [(r 4 - 4096#64, 4096)] fun q heap => H.Grant [(r 4 - 4096#64, 4096)] m heap n (q 0)) := by
  have count : (r 7).toNat = n := by
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold largeLimit at small; omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨370136#64, r, f, m, fs⟩
    ⟨.malloc, rfl, entry link df stack top _, by
      change 0 < (r 7).toNat ∧ (r 7).toNat ≤ largeLimit ∧ ∃ k, H.room m (k + units (r 7).toNat)
      rw [count]
      exact ⟨some, small, room⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have grant : (native H).Grant [(r 4 - 4096#64, 4096)] m t.mem (r 7).toNat (t.regs 0) :=
    effect .malloc rfl
  rw [count] at grant
  obtain ⟨fresh, aligned, nonzero, fits, kept, taken, live, blocks, room⟩ := grant
  have grant : H.Grant [(r 4 - 4096#64, 4096)] m t.mem n (t.regs 0) :=
    ⟨fresh, aligned, nonzero, fits, kept, taken, live, blocks, room⟩
  exact ⟨back, grant.keeps, grant⟩

/-- A call of `free`. -/
theorem leads_free (cover : lib.Covers (heapLibrary (native H)))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (block : H.block m (r 7) n) :
    Leads p lib ⟨367856#64, r, f, m, fs⟩ (Handed H ⟨367856#64, r, f, m, fs⟩
      [(r 7, n), (r 4 - 4096#64, 4096)]
      fun _ heap => H.Release [(r 4 - 4096#64, 4096)] m heap (r 7) n) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨367856#64, r, f, m, fs⟩
    ⟨.free, rfl, entry link df stack top _, ⟨n, block⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have release : (native H).Release [(r 4 - 4096#64, 4096)] m t.mem (r 7) n :=
    effect .free rfl n block
  have release : H.Release [(r 4 - 4096#64, 4096)] m t.mem (r 7) n :=
    ⟨release.kept, release.taken, release.blocks, release.room⟩
  exact ⟨back, release.keeps, release⟩

end BtcLean.Impl.ISA.X86.Chain
