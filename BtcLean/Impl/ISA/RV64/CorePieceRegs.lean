import BtcLean.Impl.ISA.RV64.CorePieceWaits

/-!
  # The record `PieceRegs`

  The registers at the copy of an opcode of `n` bytes to `dst`.

  Checked claims: none. The module only states the type for `CoreDeletePiece`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add Counts.distance)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {g r : Nat → Word}
  {sp script pattern last src data a : Word} {cap size found n : Nat}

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
