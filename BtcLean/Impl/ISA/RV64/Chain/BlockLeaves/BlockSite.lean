import BtcLean.Impl.ISA.RV64.Chain.Leaves
import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # The type `BlockSite`

  This type belongs to `BlockLeaves.lean`:
  Core's `BlockMerkleRoot` on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

/-- What the caller of a merkle root function provides, with `size` bytes for the
stack. -/
structure BlockSite (p : Permissions) (H : Heap (Data p)) (size : Nat) (txs : List Tx)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - BitVec.ofNat 64 size, size)
  /-- The places for the results. -/
  places : Places p H (r 2 - BitVec.ofNat 64 size, size) (r 10) (r 12) m
  /-- The transactions of the block. -/
  vector : TxsAt p (r 11 + 80#64) txs m
  /-- The number of transactions is not too large. -/
  small : 64 * txs.length ≤ largeLimit
  /-- There is room for the blocks. -/
  room : ∃ k, H.room m (k + units (64 * txs.length) + units (32 * txs.length))

end BtcLean.Impl.ISA.RV64.Chain
