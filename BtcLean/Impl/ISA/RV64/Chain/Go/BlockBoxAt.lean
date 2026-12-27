import BtcLean.Impl.ISA.RV64.Chain.Go.BlockAt
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxAt

/-!
  # A block of btcutil in memory

  The structure btcutil.Block has a pointer to the wire.MsgBlock, stored bytes,
  the hash, the height and the slice of the btcutil.Tx structures. A flag says
  that this slice is complete. The first call of the method Transactions makes
  the slice and sets the flag.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The structure at `a` has this block, and its slice of transactions is
complete. -/
structure BlockBoxAt (G : Program) (S : Given) (a : Word) (b : BtcLean.Block) : Prop where
  /-- The structure can be read. -/
  shown : Shown G.p.readable 8 (a, 104)
  /-- No function changes the pointer to the block. -/
  own : Within S.I (a, 8)
  /-- No function changes the slice and the flag. -/
  own' : Within S.I (a + 72#64, 25)
  /-- The block. -/
  msg : BlockAt G S (S.data a) b
  /-- The number of transactions. -/
  count : Slice S (a + 72#64) b.txs.val.length
  /-- The transactions. -/
  txs : Pointers G S (BoxAt G S) (S.data (a + 72#64)) b.txs.val
  /-- The flag. -/
  complete : readLE S.start (a + 96#64) 1 = 1#64

end BtcLean.Impl.ISA.RV64.Go
