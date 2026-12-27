import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Impl.ISA.RV64.CoreGuardLibrary

/-!
# Local static constants of Core on RV64

Core builds some constants on the first call of a function. Every call asks
`__cxa_guard_acquire` whether that has happened. The proofs cover the calls
after the first one, as the proofs of the script interpreter do.

Checked claims:

* `Built.frozen`: the guard of a constant keeps its value.
* `leads_acquire`: the call returns zero, so the caller skips the constructor.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {guard : Word} {m heap : Memory} {r : Nat → Word}

/-- The constant with the guard at `guard` has its value. -/
structure Built (p : Permissions) (lib : Library) (guard : Word) (m : Memory) : Prop where
  /-- The library has the function. -/
  cover : lib.Covers (guardLibrary p)
  /-- The function is in memory. -/
  code : Mapped coreRV64GuardAcquireBase coreRV64GuardAcquire m
  /-- The program may run it. -/
  text : TextAccess p coreRV64GuardAcquireBase coreRV64GuardAcquire.size
  /-- The guard can be read, and nothing writes it again. -/
  given : Given p 1 (guard, 1)
  /-- The constructor has run. -/
  value : readLE m guard 1 = 1#64

/-- The facts survive changes of writable bytes. -/
theorem Built.frozen (h : Built p lib guard m) (keep : Frozen p m heap) :
    Built p lib guard heap := by
  refine { h with code := fun i lt => ?_, value := (h.given.first keep 1 (by decide)).trans h.value
    }
  exact (keep _ (p.protectedCode _ (h.text.2.2 i lt))).trans (h.code i lt)

/-- The call for a constant that has its value. -/
theorem leads_acquire (built : Built p lib guard m) (link : (r 1).toNat % 2 = 0)
    (at_ : r 10 = guard) :
    Leads p lib ⟨coreRV64GuardAcquireBase, r, m⟩
      (Returned ⟨coreRV64GuardAcquireBase, r, m⟩ [] fun q _ => q 10 = 0#64) := by
  obtain ⟨cover, code, text, given, value⟩ := built
  subst at_
  obtain ⟨ready, live, allowed⟩ := cover ⟨coreRV64GuardAcquireBase, r, m⟩
    ⟨rfl, ⟨code, text⟩, link, given.shown.read, value⟩
  refine .call ready live fun t reply => .done ?_
  obtain ⟨back, same, zero⟩ := allowed t reply
  exact ⟨back, by rw [same]; exact .refl, zero⟩

end BtcLean.Impl.ISA.RV64.Chain
