import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Host
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# The frame of the hash of an outpoint

`SipHashUint256Extra` has a frame of 96 bytes and saves five registers in it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the function has saved in its frame. -/
structure HashSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m heap : Memory) : Prop where
  /-- The setting of the program. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreCoinsRV64.image heap
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The first saved register. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The second saved register. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The third saved register. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The fourth saved register. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- Only the frame has changed. -/
  changes : Changes [(r 2 - 96#64, 96)] m heap

end BtcLean.Impl.ISA.RV64.Chain
