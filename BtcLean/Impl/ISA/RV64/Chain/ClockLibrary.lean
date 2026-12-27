import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # The clock of Core on RV64

  `NodeClock::now` returns the time since 1970 in nanoseconds, a signed number
  of 64 bits. It asks the operating system, so the function stays outside the
  proof. The contract says which readings the clock may show, in whole seconds.
  A reading leaves room for two more hours, which is true until the year 2262.

  Checked claims:
  * The contract has a reply for every admitted call, if the clock can show
    some time.
  * `leads_now`: a call of `NodeClock::now` returns such a reading.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry heapScratch)
open CoreSha (Back)
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {shows : Nat → Prop}

/-- Linked address of `NodeClock::now`. -/
def coreRV64ClockBase : Word := 0x63051a

/-- The nanoseconds `ns` are a reading of the clock. -/
def Reading (shows : Nat → Prop) (ns : Nat) : Prop := ns + 2 ^ 43 ≤ 2 ^ 63 ∧ shows (ns / 10 ^ 9)

/-- The contract of `NodeClock::now`. The clock may show the seconds that satisfy
`shows`. A0 is the time in nanoseconds. -/
def clockLibrary (p : Permissions) (shows : Nat → Prop) : Library where
  ready s := s.pc = coreRV64ClockBase ∧ AbiEntry p 4096 s
  reply s t := Back s t ∧ Changes (heapScratch s) s.mem t.mem ∧
    ∃ ns, Reading shows ns ∧ t.regs 10 = BitVec.ofNat 64 ns

/-- Every admitted call has a reply if the clock can show some time. -/
theorem clockLibrary_live {now : Nat} (some : shows now) (small : now < 2 ^ 33) (s : State) :
    ∃ t, (clockLibrary p shows).reply s t := by
  refine ⟨⟨s.regs 1, fun j => if j = 10 then BitVec.ofNat 64 (now * 10 ^ 9) else s.regs j,
    s.mem⟩, ⟨rfl, rfl, fun j mem => ite_eq_right fun eq => ?_⟩, .refl, now * 10 ^ 9,
    ⟨by omega, by rwa [Nat.mul_div_cancel _ (by decide)]⟩, rfl⟩
  subst eq
  revert mem
  decide

/-- A call of `NodeClock::now`. -/
theorem leads_now (cover : lib.Covers (clockLibrary p shows)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) :
    Leads p lib ⟨6489370#64, r, m⟩ (Returned ⟨6489370#64, r, m⟩ [(r 2 - 4096#64, 4096)]
      fun q _ => ∃ ns, Reading shows ns ∧ q 10 = BitVec.ofNat 64 ns) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨6489370#64, r, m⟩ ⟨rfl, abi_entry link stack _⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, reading⟩ := allowed t reply
  exact ⟨back, changes, reading⟩

end BtcLean.Impl.ISA.RV64.Chain
