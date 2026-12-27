import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
# The registers with the script that `GetCoin` copies

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The registers with the script. -/
structure GiveText (r : Nat → Word) (d : Word) (n : Nat) (u : Nat → Word) : Prop where
  /-- The script object of the caller. -/
  u8 : u 8 = r 12 + 8#64
  /-- The bytes. -/
  u9 : u 9 = d
  /-- Their number. -/
  u20 : u 20 = BitVec.ofNat 64 n
  /-- Their end. -/
  u21 : u 21 = d + BitVec.ofNat 64 n
  /-- Their number as a word of 32 bits. -/
  u24 : u 24 = BitVec.ofNat 64 n

end BtcLean.Impl.ISA.RV64.Chain
