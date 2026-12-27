import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # The lock functions of the thread library on RV64

  Core protects the block index with the lock `cs_main`. A thread that holds the lock may take it
  again. The two functions are not part of the binary, so their contract is an assumption. It is
  for a thread that already holds the lock. Then no other thread changes the block index, and both
  functions return zero.

  Checked claims:
  * `leads_mutex`: a call of one of the functions returns zero. It changes only the lock and the
    stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (AbiEntry heapScratch)
open Wide

/-- The contract of `pthread_mutex_lock` at `f` and of `pthread_mutex_unlock` at `g`. A lock has
40 bytes. -/
def mutexLibrary (p : Permissions) (f g : Word) : Library where
  ready s := AbiEntry p 4096 s ∧ (s.pc = f ∨ s.pc = g) ∧
    Owned p.readable p.writable 8 (s.regs 10, 40) ∧
      Apart (s.regs 2 - 4096#64, 4096) (s.regs 10, 40)
  reply s u := CoreSha.Back s u ∧ Changes ((s.regs 10, 40) :: heapScratch s) s.mem u.mem ∧
    u.regs 10 = 0#64

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f g pc : Word}

/-- A call of one of the functions. -/
theorem leads_mutex (cover : lib.Covers (mutexLibrary p f g)) (link : (r 1).toNat % 2 = 0)
    (stack : Owned p.readable p.writable 16 (r 2 - 4096#64, 4096)) (at_ : pc = f ∨ pc = g)
    (own : Owned p.readable p.writable 8 (r 10, 40))
    (gap : Apart (r 2 - 4096#64, 4096) (r 10, 40)) :
    Leads p lib ⟨pc, r, m⟩ (Returned ⟨pc, r, m⟩ [(r 10, 40), (r 2 - 4096#64, 4096)] fun q _ =>
      q 10 = 0#64) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨pc, r, m⟩ ⟨abi_entry link stack _, at_, own, gap⟩
  refine .call ready live fun u reply => .done ?_
  obtain ⟨back, changes, result⟩ := allowed u reply
  exact ⟨back, changes, result⟩

end BtcLean.Impl.ISA.RV64.Chain
