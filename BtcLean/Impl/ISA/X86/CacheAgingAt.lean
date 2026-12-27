import BtcLean.Impl.ISA.X86.CacheBody

/-!
  # The frame of the code that ages Core's signature cache on x86-64

  CuckooCache::cache::epoch_check counts the new entries. When the counter is
  zero, it looks at the ages of all entries. This module names its frame, the
  ranges that it changes and the facts at each point of it.

  Checked claims:
  * The ranges belong to those that a new entry may change.
-/

namespace BtcLean.Impl.ISA.X86.CacheAging

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open CacheTables
open Core (CacheImports CacheTable)

/-- The linked address of the function. -/
abbrev here : Word := coreAMD64CuckooEpochCheckBase

/-- The function with its 24-byte frame. It calls no other function. -/
abbrev frame : Frame where
  base := here
  code := coreAMD64CuckooEpochCheck
  table := []
  own := 8#64
  depth := 0
  size := 24
  free := []

/-- The ranges that the function changes. -/
abbrev touched (T : CacheTable) : List (Word × Nat) := [T.counter, T.markRange, T.epochRange]

/-- They belong to the ranges that a new entry may change. -/
theorem touched_moving : ∀ x ∈ touched T, x ∈ T.moving := by
  simp [touched, CacheTable.moving]

/-- The facts at a point of the function. It leaves the live registers alone,
and RDI addresses the table. -/
structure At (p : Permissions) (sp fs : Word) (T : CacheTable) (I : CacheImports)
    (guard back : Word) (base : Memory) (r : Nat → Word) (off : Word) (t : State) : Prop where
  /-- The point in the code. -/
  body : Body frame p sp fs T I guard back (touched T) base r r off t
  /-- The table. -/
  object : t.regs 7 = T.place + 208#64

end BtcLean.Impl.ISA.X86.CacheAging
