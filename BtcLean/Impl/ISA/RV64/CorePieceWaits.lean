import BtcLean.Impl.ISA.RV64.CoreDeleteAsk
import BtcLean.Impl.ISA.RV64.CoreHeapCall
import BtcLean.Impl.ISA.ScriptGrowth

/-!
  # The record `PieceWaits`

  The registers while a kept opcode waits.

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

/-- The registers while a kept opcode waits. -/
structure PieceWaits (g r : Nat → Word) (sp script pattern last src : Word) (found n : Nat) :
    Prop where
  /-- The registers of the whole scan. -/
  live : DeleteLive g r sp script pattern last found
  /-- S0: the opcode. -/
  first : r 8 = src
  /-- S11: its end. -/
  cur : r 27 = src + word n

end BtcLean.Impl.ISA.RV64.CoreSpend
