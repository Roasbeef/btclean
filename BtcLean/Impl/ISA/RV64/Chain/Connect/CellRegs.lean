import BtcLean.Impl.ISA.RV64.WideCall

/-!
# The registers of the loop that reads the heights

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The registers of the loop over the inputs. -/
structure CellRegs (r : Nat → Word) (heap : Memory) (a : Word) (j : Nat) (u : Nat → Word) :
    Prop where
  /-- The start of the inputs. -/
  u11 : u 11 = readLE heap a 8
  /-- The offset of the input. -/
  u19 : u 19 = BitVec.ofNat 64 (104 * j)
  /-- The mask for the height. -/
  u20 : u 20 = 2147483647#64
  /-- A part of the frame. -/
  u25 : u 25 = r 2 - 4208#64
  /-- The reason in the state object. -/
  u27 : u 27 = r 2 - 488#64
  /-- The message in the state object. -/
  slot : readLE heap (r 2 - 3088#64) 8 = r 2 - 456#64

end BtcLean.Impl.ISA.RV64.Chain
