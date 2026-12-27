import BtcLean.Impl.ISA.RV64.Chain.ClockLibrary
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The clock of Core on x86-64

  `NodeClock::now` returns the time since 1970 in nanoseconds, a signed number
  of 64 bits. It asks the operating system, so the function stays outside the
  proof. The contract says which readings the clock may show, in whole seconds.

  Checked claims:
  * The contract has a reply for every admitted call, if the clock can show
    some time.
  * `leads_now`: a call of `NodeClock::now` returns such a reading.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Reading)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {shows : Nat → Prop}

/-- The contract of `NodeClock::now`. The clock may show the seconds that satisfy
`shows`. RAX is the time in nanoseconds. -/
def clockLibrary (p : Permissions) (shows : Nat → Prop) : Library where
  ready s := s.pc = 8420800#64 ∧ SysVEntry p 4096 s
  reply s t := CoreSha.Back s t ∧ Changes [scratch s] s.mem t.mem ∧
    ∃ ns, Reading shows ns ∧ t.regs 0 = BitVec.ofNat 64 ns

/-- Every admitted call has a reply if the clock can show some time. -/
theorem clockLibrary_live {now : Nat} (some : shows now) (small : now < 2 ^ 33) (s : State) :
    ∃ t, (clockLibrary p shows).reply s t := by
  refine ⟨{ s with
    pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then BitVec.ofNat 64 (now * 10 ^ 9)
      else if j = dfSlot then 0 else s.regs j }, ⟨rfl, rfl, fun j mem => ?_, rfl, ?_⟩, .refl,
    now * 10 ^ 9, ⟨by omega, by rwa [Nat.mul_div_cancel _ (by decide)]⟩, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]

/-- A call of `NodeClock::now`. -/
theorem leads_now (cover : lib.Covers (clockLibrary p shows))
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) :
    Leads p lib ⟨8420800#64, r, f, m, fs⟩ (Returned saved ⟨8420800#64, r, f, m, fs⟩
      [(r 4 - 4096#64, 4096)] fun q _ => ∃ ns, Reading shows ns ∧ q 0 = BitVec.ofNat 64 ns) := by
  have aligned := stack.aligned
  have low : Owned (reads p) (writes p) 1 (r 4 - 4096#64, 4096) := by region
  obtain ⟨ready, live, allowed⟩ := cover ⟨8420800#64, r, f, m, fs⟩
    ⟨rfl, by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at aligned ⊢
      omega, ⟨top.read, link⟩, df, low.read, low.write⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, reading⟩ := allowed t reply
  exact .of back changes reading

end BtcLean.Impl.ISA.X86.Chain
