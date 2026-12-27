import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.TreeLibrary

/-!
  # The lock functions of the thread library on x86-64

  Core protects the block index with the lock `cs_main`. A thread that holds the lock may take it
  again. The two functions are not part of the binary, so their contract is an assumption. It is
  for a thread that already holds the lock. Then no other thread changes the block index, and both
  functions return zero.

  Checked claims:
  * `mutexLibrary_live`: the contract has a reply for every call.
  * `leads_mutex`: a call of one of the functions returns zero. It changes only the lock and the
    stack.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The contract of `pthread_mutex_lock` at 368672 and of `pthread_mutex_unlock` at 366592. A lock
has 40 bytes. The result has 32 bits. -/
def mutexLibrary (p : Permissions) : Library where
  ready s := SysVEntry p 4096 s ∧ (s.pc = 368672#64 ∨ s.pc = 366592#64) ∧
    Owned (reads p) (writes p) 8 (s.regs 7, 40) ∧ Apart (s.regs 4 - 4096#64, 4104) (s.regs 7, 40)
  reply s t := CoreSha.Back s t ∧ Changes [(s.regs 7, 40), scratch s] s.mem t.mem ∧
    (t.regs 0).setWidth 32 = 0#32

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {f : Flags} {fs pc : Word}

/-- Every call has a reply. -/
theorem mutexLibrary_live (s : State) : ∃ t, (mutexLibrary p).reply s t := by
  refine ⟨{ s with
    pc := readLE s.mem (s.regs 4) 8
    regs := fun j => if j = 4 then s.regs 4 + 8 else if j = 0 then 0 else if j = dfSlot then 0
      else s.regs j }, ⟨rfl, rfl, fun j mem => ?_, rfl, ?_⟩, .refl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [State.directionFlag, dfSlot]

/-- A call of one of the functions. -/
theorem leads_mutex (cover : lib.Covers (mutexLibrary p)) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (at_ : pc = 368672#64 ∨ pc = 366592#64)
    (own : Owned (reads p) (writes p) 8 (r 7, 40))
    (gap : Apart (r 4 - 4096#64, 4104) (r 7, 40)) :
    Leads p lib ⟨pc, r, f, m, fs⟩ (Returned saved ⟨pc, r, f, m, fs⟩
      [(r 7, 40), (r 4 - 4096#64, 4096)] fun q _ => (q 0).setWidth 32 = 0#32) := by
  obtain ⟨ready, live, allowed⟩ := cover ⟨pc, r, f, m, fs⟩
    ⟨sysv_entry link df stack top _, at_, own, gap⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, changes, result⟩ := allowed t reply
  exact .of back changes result

end BtcLean.Impl.ISA.X86.Chain
