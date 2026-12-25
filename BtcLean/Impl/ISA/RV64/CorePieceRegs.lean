import BtcLean.Impl.ISA.RV64.CorePieceWaits

/-!
  # The registers of FindAndDelete before a copy

  They hold a kept opcode, its new place and its length.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The registers at the copy of an opcode of `n` bytes to `dst`. -/
structure PieceRegs (g r : Nat → Word) (sp script pattern last src dst : Word) (found n : Nat) :
    Prop where
  /-- The registers before. -/
  waits : PieceWaits g r sp script pattern last src found n
  /-- S1: the destination. -/
  place : r 9 = dst
  /-- S2: the length. -/
  many : r 18 = word n
  /-- S9: the same after a sign extension. -/
  count : r 25 = word n

end BtcLean.Impl.ISA.RV64.CoreSpend
