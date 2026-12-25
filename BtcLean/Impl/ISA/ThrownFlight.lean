import BtcLean.Impl.ISA.Heap

/-!
  # Exceptions on their way

  The C++ runtime keeps records about the exceptions that have been thrown
  and caught. A program does not read them. It only has to call the runtime
  in the right order. So a contract names the two states of the records that
  matter for this order and leaves their contents open.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The records of the exception runtime beside the allocator `H`. -/
structure Flight {ok : Word → Prop} (H : Heap ok) where
  /-- The exception with this header has been thrown, and its handler has
  not started. -/
  raised : Memory → Word → Prop
  /-- One exception has been caught, and its handler has not finished. -/
  caught : Memory → Prop
  /-- Writes to taken bytes do not change what has been thrown. -/
  raised_eq : ∀ m heap, (∀ x, ¬ H.taken m x → heap x = m x) → raised heap = raised m
  /-- Nor do they change what has been caught. -/
  caught_eq : ∀ m heap, (∀ x, ¬ H.taken m x → heap x = m x) → caught heap = caught m

end BtcLean.Impl.ISA
