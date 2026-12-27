import BtcLean.Impl.ISA.RV64.Parse.Tighter

/-!
  # Records and the values that they represent on RV64

  Checked claims: none. The module describes a kind of record.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Chain Wide

/-- A kind of record that represents values of type `α`. -/
structure RowLayout (α : Type) where
  /-- The record at an address represents a value, and the program never writes
  its bytes. -/
  holds : Permissions → Word → α → Memory → Prop
  /-- The size of a record. -/
  step : Nat
  /-- The offsets of the bytes that a move copies. The others are padding. -/
  live : Nat → Prop
  /-- The offsets of the bytes that represent the value. -/
  core : Nat → Prop := live
  /-- A move copies them. -/
  within : ∀ {i}, core i → live i := by exact fun own => own
  /-- What else the reader needs to know about the bytes of the record. -/
  extra : (Nat → BitVec 8) → Prop := fun _ => True
  /-- A move keeps it. -/
  moves : ∀ {f g}, (∀ i < step, live i → g i = f i) → extra f → extra g := by
    exact fun _ _ => trivial
  /-- Fewer writable bytes do no harm. -/
  mono : ∀ {p q a x m}, Tighter p q → holds p a x m → holds q a x m

end BtcLean.Impl.ISA.RV64.Parse
