import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # The C allocator calls of Core's block validation on RV64

  Scripts keep long contents in blocks of `malloc`. The contracts are those of
  `operator new` and `operator delete` in another form.

  Checked claims:
  * `leads_malloc`: `malloc` returns a new block.
  * `leads_free`: `free` takes a block back.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry Data HeapService heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}
  {n : Nat}

/-- A call of `malloc`. -/
theorem leads_malloc (cover : lib.Covers (heapLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (size : r 10 = BitVec.ofNat 64 n) (some : 0 < n) (small : n ≤ largeLimit)
    (room : ∃ k, H.room m (k + units n)) :
    Leads p lib ⟨399040#64, r, m⟩ (Handed H ⟨399040#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q heap => H.Grant [(r 2 - 4096#64, 4096)] m heap n (q 10)) := by
  have count : (r 10).toNat = n := by
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold largeLimit at small; omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨399040#64, r, m⟩ ⟨.malloc, rfl, abi_entry link stack _,
    by
    change 0 < (r 10).toNat ∧ (r 10).toNat ≤ largeLimit ∧ ∃ k, H.room m (k + units (r 10).toNat)
    rw [count]
    exact ⟨some, small, room⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have grant : H.Grant [(r 2 - 4096#64, 4096)] m t.mem (r 10).toNat (t.regs 10) :=
    effect .malloc rfl
  rw [count] at grant
  exact ⟨back, grant.keeps, grant⟩

/-- A call of `free`. -/
theorem leads_free (cover : lib.Covers (heapLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (block : H.block m (r 10) n) :
    Leads p lib ⟨396512#64, r, m⟩ (Handed H ⟨396512#64, r, m⟩
      [(r 10, n), (r 2 - 4096#64, 4096)]
      fun _ heap => H.Release [(r 2 - 4096#64, 4096)] m heap (r 10) n) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨396512#64, r, m⟩ ⟨.free, rfl,
    abi_entry link stack _, ⟨n, block⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have release : H.Release [(r 2 - 4096#64, 4096)] m t.mem (r 10) n := effect .free rfl n block
  exact ⟨back, release.keeps, release⟩

end BtcLean.Impl.ISA.RV64.Chain
