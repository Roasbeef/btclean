import BtcLean.Consensus.BlockStateless
import BtcLean.Impl.ISA.RV64.Chain.CheckBlockHeader
import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.RV64.Chain.CheckTransaction

/-!
  # The type `Wish`

  This type belongs to `Frame.lean`:
  the frame of CheckBlock in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The two requests of the caller are in registers. -/
structure Wish (r u : Nat → Word) : Prop where
  /-- The block. -/
  u8 : u 8 = r 10
  /-- The wish for the merkle root. -/
  u18 : u 18 = r 14
  /-- The wish for the proof of work. -/
  u19 : u 19 = r 13

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
