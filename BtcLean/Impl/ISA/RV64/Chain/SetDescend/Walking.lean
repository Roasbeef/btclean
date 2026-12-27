import BtcLean.Impl.ISA.RV64.Chain.SetFrame

/-!
  # The type `Walking`

  This type belongs to `SetDescend.lean`:
  the walk to the place of a new outpoint in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- The facts that every step of the walk keeps. -/
structure Walking (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell h : Word)
    (t : Shape) (key : Word → OutPoint) (k : OutPoint) (r : Nat → Word) (m1 m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p lib cell r heap
  /-- The registers. -/
  regs : InsertRegs cell h r u
  /-- The changes. -/
  step : Since H [] [(r 2 - 4192#64, 4192)] 0 m heap
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- The set. -/
  set : SetAt p H h t key m1 heap
  /-- The outpoint. -/
  holds : Holds (r 11) k heap

end BtcLean.Impl.ISA.RV64.Chain
