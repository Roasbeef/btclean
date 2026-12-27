import BtcLean.Impl.ISA.RV64.Chain.StreamLibrary

/-!
  # The type `Messaging`

  This type belongs to `StreamTexts.lean`:
  the message that a reject path prints into a string stream.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A reject path has the strings `ts` and a stream at `a` with the blocks `bs`. -/
structure Messaging (p : Permissions) (H : Heap (Data p)) (M : StreamModel p)
    (R : List (Word × Nat)) (c : Nat) (a : Word) (bs : List (Word × Nat)) (ts : List Text)
    (m1 m : Memory) : Prop where
  /-- The strings. -/
  texts : Texts p H R c ts m1 m
  /-- The stream. -/
  stream : Streaming p H M a bs m
  /-- Its blocks are new. -/
  new : ∀ q ∈ bs, Unused H m1 q
  /-- They are not the blocks of the strings. -/
  others : ∀ t ∈ ts, ∀ q ∈ t.blocks, ∀ g ∈ bs, q.1 ≠ g.1

end BtcLean.Impl.ISA.RV64.Chain
