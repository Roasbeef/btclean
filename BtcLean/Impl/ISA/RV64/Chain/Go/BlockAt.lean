import BtcLean.Block.Block
import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt

/-!
  # A block of btcd in memory

  The structure wire.MsgBlock has 128 bytes: the header and the slice of
  pointers to the transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The structure at `a` is this block. -/
structure BlockAt (G : Program) (S : Given) (a : Word) (b : BtcLean.Block) : Prop where
  /-- The structure can be read. -/
  shown : Shown G.p.readable 8 (a, 128)
  /-- No function changes it. -/
  own : Within S.I (a, 128)
  /-- The header. -/
  header : HeaderAt G S a b.header
  /-- The number of transactions. -/
  count : Slice S (a + 104#64) b.txs.val.length
  /-- The transactions. -/
  txs : Pointers G S (TxAt G S) (S.data (a + 104#64)) b.txs.val

end BtcLean.Impl.ISA.RV64.Go
