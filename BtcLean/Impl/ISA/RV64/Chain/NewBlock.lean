import BtcLean.Impl.ISA.RV64.Chain.BlockTree
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt

/-!
  # A new block for btcd's maybeAcceptBlock

  The caller has checked the block on its own with checkBlockSanity, and the database does not
  have it.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockRules
open BtcLean.Consensus.Pow
open Go

/-- The structure at `x` is the new block `B`. Its structures btcutil.Tx are at `bs`. -/
structure NewBlock (G : Program) (C : CoinView) (S : Given)
    (stored : Hash256 → Option BtcLean.Block) (x : Word) (bs : List Word) (B : BtcLean.Block) :
    Prop where
  /-- The block. -/
  box : BlockBoxAt G S x B
  /-- The structures of the transactions. -/
  boxes : ∀ i < B.txs.val.length,
    bs[i]? = some (S.data (S.data (x + 72#64) + BitVec.ofNat 64 (8 * i)))
  /-- The size is a 32-bit integer. -/
  size : B.size < 2 ^ 31
  /-- The proof of work is right. -/
  work : powVerdict C.pow.powLimit B.header true = none
  /-- The body is right. -/
  body : BodyChecked B
  /-- The database does not have the block. -/
  fresh : stored B.header.hash = none

end BtcLean.Impl.ISA.RV64.Chain
