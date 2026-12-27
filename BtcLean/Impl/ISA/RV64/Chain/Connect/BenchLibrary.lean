import BtcLean.Impl.ISA.RV64.Chain.Connect.BenchCall

/-!
# The contract for the time measurements of `ConnectBlock`

The contract has the condition that the user has not asked for the log category `bench`. This is
the default. Then the functions change their own stack only.

Checked claims:

* `benchLibrary_live`: every admitted call has a reply.
* `leads_bench`: a call of one of the functions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word}

/-- The contract. Each function may use 16 KiB of the stack. The log does not accept messages of the
category `bench`. -/
def benchLibrary (p : Permissions) : Library where
  ready s := AbiEntry p 16384 s ∧ ∃ f : BenchCall, s.pc = f.base ∧ f.Arguments s.regs
  reply s t := Back s t ∧ Changes [(s.regs 2 - 16384#64, 16384)] s.mem t.mem ∧
    ∀ f : BenchCall, s.pc = f.base → f.asks = true → t.regs 10 = 0#64

/-- Every admitted call has a reply. -/
theorem benchLibrary_live (s : State) : ∃ t, (benchLibrary p).reply s t :=
  ⟨⟨s.regs 1, fun j => if j = 10 then 0#64 else s.regs j, s.mem⟩,
    ⟨rfl, rfl, fun j mem => ite_eq_right (by rintro rfl; revert mem; decide)⟩, .refl,
    fun _ _ _ => rfl⟩

/-- A call of one of the functions. -/
theorem leads_bench (f : BenchCall) (cover : lib.Covers (benchLibrary p))
    (link : (r 1).toNat % 2 = 0) (stack : Owned p.readable p.writable 16 (r 2 - 16384#64, 16384))
    (arguments : f.Arguments r) :
    Leads p lib ⟨f.base, r, m⟩ (Returned ⟨f.base, r, m⟩ [(r 2 - 16384#64, 16384)] fun q _ =>
      f.asks = true → q 10 = 0#64) := by
  have entry : AbiEntry p 16384 ⟨f.base, r, m⟩ := by
    refine ⟨?_, link, stack.read, stack.write⟩
    have := stack.aligned
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢
    omega
  obtain ⟨ready, live, allowed⟩ := cover ⟨f.base, r, m⟩ ⟨entry, f, rfl, arguments⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, answer⟩ := allowed t reply
  exact ⟨back, changes, answer f rfl⟩

end BtcLean.Impl.ISA.RV64.Chain
