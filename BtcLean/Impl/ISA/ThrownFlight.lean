import BtcLean.Impl.ISA.HeapWork

/-!
  # Exceptions on their way

  The C++ runtime keeps records about the exceptions that have been thrown
  and caught. A program does not read them. It only has to call the runtime
  in the right order. So a contract names the two states of the records that
  matter for this order and leaves their contents open.

  Checked claims:
  * Stores of the program to its own bytes do not change these states.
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

variable {ok : Word → Prop} {H : Heap ok} {m heap : Memory} {rs : List (Word × Nat)} {a : Word}

/-- A store to owned ranges keeps every byte that is not taken. -/
private theorem untaken (keep : Changes rs m heap) (own : ∀ r ∈ rs, H.Owned m r.1 r.2) (x : Word)
    (free : ¬ H.taken m x) : heap x = m x :=
  keep x (outside_iff.mpr fun r mem hit => free ((own r mem).hit hit))

/-- The exception is still on its way. -/
theorem Flight.raised_changes (F : Flight H) (h : F.raised m a) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, H.Owned m r.1 r.2) : F.raised heap a :=
  F.raised_eq m heap (untaken keep own) ▸ h

/-- The handler is still running. -/
theorem Flight.caught_changes (F : Flight H) (h : F.caught m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, H.Owned m r.1 r.2) : F.caught heap :=
  F.caught_eq m heap (untaken keep own) ▸ h

end BtcLean.Impl.ISA
