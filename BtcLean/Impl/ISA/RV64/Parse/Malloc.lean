import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # Calls of `malloc` on RV64

  Checked claims:
  * `leads_malloc`: `malloc` returns a new block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data heapLibrary)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m : Memory} {r : Nat → Word}
  {n : Nat}

/-- A call of `malloc`. -/
theorem leads_malloc (cover : lib.Covers (heapLibrary H)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096))
    (size : r 10 = BitVec.ofNat 64 n) (some : 0 < n) (small : n ≤ largeLimit)
    (room : ∃ k, H.room m (k + units n)) :
    Leads p lib ⟨399040#64, r, m⟩ (Handed H ⟨399040#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q heap => H.Grant [(r 2 - 4096#64, 4096)] m heap n (q 10) ∧ q 10 ≠ 0#64) := by
  have count : (r 10).toNat = n := by
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold largeLimit at small; omega)]
  obtain ⟨ready, live, allowed⟩ := cover ⟨399040#64, r, m⟩ ⟨.malloc, rfl, abi_entry link stack _, by
    change 0 < (r 10).toNat ∧ (r 10).toNat ≤ largeLimit ∧ ∃ k, H.room m (k + units (r 10).toNat)
    rw [count]
    exact ⟨some, small, room⟩⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, effect⟩ := allowed t reply
  have grant : H.Grant [(r 2 - 4096#64, 4096)] m t.mem (r 10).toNat (t.regs 10) :=
    effect .malloc rfl
  rw [count] at grant
  exact ⟨back, grant.keeps, grant, grant.nonzero⟩

end BtcLean.Impl.ISA.RV64.Parse
