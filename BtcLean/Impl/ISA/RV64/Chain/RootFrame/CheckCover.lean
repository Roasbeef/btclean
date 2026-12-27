import BtcLean.Consensus.BlockMerkle
import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves
import BtcLean.Impl.ISA.RV64.Chain.TextLength
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The type `CheckCover`

  This type belongs to `RootFrame.lean`:
  the frame of CheckMerkleRoot in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

/-- The functions that the check calls. -/
structure CheckCover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop extends
    RootCover p lib H where
  /-- `strlen`. -/
  texts : lib.Covers (textLibrary p)

end BtcLean.Impl.ISA.RV64.Chain
