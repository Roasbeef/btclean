import BtcLean.Consensus.BlockMerkle
import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves
import BtcLean.Impl.ISA.RV64.Chain.TextLength
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The type `Flag`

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

/-- A flag of an object. If it is set then `P` holds. -/
structure Flag (p : Permissions) (H : Heap (Data p)) (a : Word) (P : Prop) (m : Memory) : Prop where
  /-- The program may use the byte. -/
  own : Owned p.readable p.writable 1 (a, 1)
  /-- The byte is in use. -/
  taken : H.Owned m a 1
  /-- The meaning. -/
  value : readLE m a 1 ≠ 0#64 → P

end BtcLean.Impl.ISA.RV64.Chain
