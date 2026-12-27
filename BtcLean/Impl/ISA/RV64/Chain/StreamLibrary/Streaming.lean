import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.StreamLibrary.StreamModel

/-!
  # The type `Streaming`

  This type belongs to `StreamLibrary.lean`:
  the string streams of the C++ library on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A `std::ostringstream` at the address `a` with the blocks `bs`. -/
structure Streaming (p : Permissions) (H : Heap (Data p)) (M : StreamModel p) (a : Word)
    (bs : List (Word × Nat)) (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (a, 376)
  /-- The object is in use. -/
  taken : H.Owned m a 376
  /-- The blocks are in use. -/
  live : ∀ q ∈ bs, 0 < q.2 ∧ q.1 ≠ 0#64 ∧ H.block m q.1 q.2
  /-- They are not inside the object. -/
  apart : ∀ q ∈ bs, Apart q (a, 376)
  /-- What the library knows. -/
  state : M.holds a bs m

end BtcLean.Impl.ISA.RV64.Chain
