import BtcLean.Impl.ISA.RV64.Parse.Tighter

/-!
  # Records and the values that they represent on RV64

  Checked claims: none. The module describes a kind of record.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Chain Wide

/-- A kind of record that represents values of type `α`. -/
structure Layout (α : Type) where
  /-- The record at an address represents a value, and the program never writes
  its bytes. -/
  holds : Permissions → Word → α → Memory → Prop
  /-- The size of a record. -/
  step : Nat
  /-- The offsets of the bytes that matter. The others are padding. -/
  live : Nat → Prop
  /-- Fewer writable bytes do no harm. -/
  mono : ∀ {p q a x m}, Tighter p q → holds p a x m → holds q a x m

end BtcLean.Impl.ISA.RV64.Parse
