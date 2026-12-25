import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.CoreShaBack
import BtcLean.Impl.ISA.RV64.CoreShaEntry
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The guard of static variables in RV64 Core

  Core builds some constants on the first use of a function. On RV64 every
  call asks __cxa_guard_acquire if that has happened. The first byte of the
  guard is then one, and the function returns zero without a write.

  The function starts with a fence, which this machine model does not
  have. So its code stays outside the proof. The contract only covers
  constants that have been built.

  Checked claims:
  * Every admitted call has at least one reply.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open CoreSha (Back)

/-- The contract for __cxa_guard_acquire. A0 is the address of the guard. -/
def guardLibrary (p : Permissions) : Library where
  ready s := s.pc = coreRV64GuardAcquireBase ∧
    (Mapped coreRV64GuardAcquireBase coreRV64GuardAcquire s.mem ∧
      TextAccess p coreRV64GuardAcquireBase coreRV64GuardAcquire.size) ∧
    (s.regs 1).toNat % 2 = 0 ∧ Span p.readable (s.regs 10) 1 ∧ readLE s.mem (s.regs 10) 1 = 1
  reply s t := Back s t ∧ t.mem = s.mem ∧ t.regs 10 = 0

/-- Every admitted call has a reply. The contract is not vacuous. -/
theorem guardLibrary_replies {p : Permissions} {s : State} : ∃ t, (guardLibrary p).reply s t := by
  refine ⟨⟨s.regs 1, fun j => if j = 10 then 0 else s.regs j, s.mem⟩,
    ⟨rfl, rfl, fun j mem => ?_⟩, rfl, rfl⟩
  refine ite_eq_right fun eq => ?_
  subst eq
  revert mem
  decide

end BtcLean.Impl.ISA.RV64
