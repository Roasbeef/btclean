import BtcLean.Impl.ISA.RV64.Chain.StateInvalid

/-!
  # The type `Text`

  This type belongs to `Texts.lean`:
  the strings of a reject path in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

/-- A string object: its address, its length and its block on the heap. -/
structure Text where
  /-- The address of the object. -/
  at_ : Word
  /-- The length. -/
  size : Nat
  /-- The block, if there is one. -/
  blocks : List (Word × Nat)

end BtcLean.Impl.ISA.RV64.Chain
