import BtcLean.Block.Block
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt

/-!
  # A block of btcd in memory on x86-64

  The structure wire.MsgBlock has 128 bytes: the header and the slice of
  pointers to the transactions. The address of the local time zone is that of the
  linked binary, so the header is the only part that differs from RV64.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Slice Pointers TxAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The structure at `a` is this block. -/
structure BlockAt (G : Program) (S : Given) (a : Word) (b : BtcLean.Block) : Prop where
  /-- The structure can be read. -/
  shown : Shown (reads G.p) 8 (a, 128)
  /-- No function changes it. -/
  own : Within S.I (a, 128)
  /-- The header. -/
  header : HeaderAt G S a b.header
  /-- The number of transactions. -/
  count : Slice S (a + 104#64) b.txs.val.length
  /-- The transactions. -/
  txs : Pointers G.base S (TxAt G.base S) (S.data (a + 104#64)) b.txs.val

end BtcLean.Impl.ISA.X86.Go
