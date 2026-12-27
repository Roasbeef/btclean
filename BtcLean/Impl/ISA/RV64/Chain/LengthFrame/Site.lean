import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.SizePrefix

/-!
  # The type `Site`

  This type belongs to `LengthFrame.lean`:
  the frame of Core's size computation on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core (Storage)
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

/-- What the caller provides: a stack, a stream and a counter. -/
structure Site (p : Permissions) (counter : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the function that it calls. -/
  stack : Owned p.readable p.writable 8 (r 2 - 160#64, 160)
  /-- The address of the counter in the stream object. -/
  stream : Shown p.readable 8 (r 11 + 8#64, 8)
  /-- Its value. -/
  target : readLE m (r 11 + 8#64) 8 = counter
  /-- The counter. -/
  count : Owned p.readable p.writable 8 (counter, 8)
  /-- The stack is new. -/
  one : Apart (r 2 - 160#64, 160) (r 11 + 8#64, 8)
  /-- The counter is not on the stack. -/
  two : Apart (r 2 - 160#64, 160) (counter, 8)
  /-- The counter is not in the stream object. -/
  three : Apart (counter, 8) (r 11 + 8#64, 8)

end BtcLean.Impl.ISA.RV64.Chain
