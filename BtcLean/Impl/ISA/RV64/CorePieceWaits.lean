import BtcLean.Impl.ISA.RV64.CoreDeleteLive

/-!
  # The registers of FindAndDelete while an opcode waits

  The function makes room for a kept opcode before it copies it.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)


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
