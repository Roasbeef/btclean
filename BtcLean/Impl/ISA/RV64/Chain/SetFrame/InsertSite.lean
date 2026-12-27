import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.KeySet

/-!
  # The type `InsertSite`

  This type belongs to `SetFrame.lean`:
  the frame of the insertion into a set in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE readByte storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- What the caller of the insertion provides. A0 is the set and A1 the outpoint. -/
structure InsertSite (p : Permissions) (H : Heap (Data p)) (h : Word) (t : Shape)
    (key : Word → OutPoint) (k : OutPoint) (R : List (Word × Nat)) (c : Nat) (r : Nat → Word)
    (m1 m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4192#64, 4192)
  /-- The stack was in use before the set had a node. -/
  stackTaken : H.Owned m1 (r 2 - 4192#64) 4192
  /-- The place of the header. -/
  header : r 10 + 8#64 = h
  /-- The changes since then. -/
  before : Since H [] R c m1 m
  /-- The set. -/
  set : SetAt p H h t key m1 m
  /-- The set is not on this part of the stack. -/
  gap : Apart (r 2 - 4192#64, 4192) (h, 40)
  /-- The outpoint is never written. -/
  given : Given p 4 (r 11, 36)
  /-- Its value. -/
  holds : Holds (r 11) k m
  /-- One request succeeds. -/
  room : ∃ k, H.room m (k + 1)

end BtcLean.Impl.ISA.RV64.Chain
