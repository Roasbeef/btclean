import BtcLean.Impl.ISA.RV64.Chain.Active.MutexLibrary

/-!
  # The lock of Core's block index on RV64

  The program finds the lock `cs_main` and the two functions of the thread library in a table that
  the loader fills.

  Checked claims:
  * `MainLock.frozen`: the table stays in memory during a run.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of the lock `cs_main`. -/
abbrev mainLock : Word := 13623640#64

/-- The lock and the table entries for it. The function that takes a lock is at `f`, and the
function that releases it is at `g`. -/
structure MainLock (p : Permissions) (lib : Library) (f g : Word) (m : Memory) : Prop where
  /-- The program may read the entry that tells whether there are threads. -/
  threads : Shown p.readable 8 (13659328#64, 8)
  /-- It never writes this entry. -/
  threadsFixed : Fixed p.writable (13659328#64, 8)
  /-- It may read the pointer to the lock. -/
  place : Shown p.readable 8 (13650824#64, 8)
  /-- It never writes the pointer. -/
  placeFixed : Fixed p.writable (13650824#64, 8)
  /-- The pointer leads to the lock. -/
  placeValue : readLE m 13650824#64 8 = mainLock
  /-- The program may read the pointer to the first function. -/
  take : Shown p.readable 8 (13656552#64, 8)
  /-- It never writes this pointer. -/
  takeFixed : Fixed p.writable (13656552#64, 8)
  /-- The first function. -/
  takeValue : readLE m 13656552#64 8 = f
  /-- Its address is even. -/
  takeEven : f.toNat % 2 = 0
  /-- The program may read the pointer to the second function. -/
  leave : Shown p.readable 8 (13653352#64, 8)
  /-- It never writes this pointer. -/
  leaveFixed : Fixed p.writable (13653352#64, 8)
  /-- The second function. -/
  leaveValue : readLE m 13653352#64 8 = g
  /-- Its address is even. -/
  leaveEven : g.toNat % 2 = 0
  /-- The lock. -/
  own : Owned p.readable p.writable 8 (mainLock, 40)
  /-- The library has the two functions. -/
  cover : lib.Covers (mutexLibrary p f g)

/-- The table stays in memory during a run. -/
theorem MainLock.frozen {p : Permissions} {lib : Library} {f g : Word} {m heap : Memory}
    (h : MainLock p lib f g m) (same : Frozen p m heap) : MainLock p lib f g heap := by
  have one := fixed_copy same h.placeFixed
  have two := fixed_copy same h.takeFixed
  have three := fixed_copy same h.leaveFixed
  have first := h.placeValue
  have second := h.takeValue
  have third := h.leaveValue
  exact { h with
    placeValue := by rv_fact
    takeValue := by rv_fact
    leaveValue := by rv_fact }

end BtcLean.Impl.ISA.RV64.Chain
