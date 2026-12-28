import BtcLean.Impl.ISA.X86.BtcdDecode.BufferRead
import BtcLean.Impl.ISA.X86.BtcdDecode.Tables

/-!
  # The arguments of the transaction reader of btcd on x86-64

  The function gets the transaction, the reader, the kind of transactions, a scratch
  buffer and the script buffer.

  Checked claims: `TxArgs` states what the registers hold at the entry.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.Go Wide

/-- The arguments of `MsgTx.btcDecode`. RAX has the transaction, RBX and RCX the
reader, R8 a scratch buffer of eight bytes and R11 the script buffer. -/
structure TxArgs (G : Program) (r : Nat → Word) : Prop where
  /-- The function may write the area of its caller. -/
  spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 64)
  /-- It may write the transaction. -/
  tx : Owned (reads G.p) (writes G.p) 8 (r 0, 64)
  /-- It may write the reader. -/
  self : Owned (reads G.p) (writes G.p) 8 (r 1, 40)
  /-- It may write the scratch buffer. -/
  buf : Owned (reads G.p) (writes G.p) 1 (r 8, 8)
  /-- The reader is a `*bytes.Buffer`. -/
  table : r 3 = bufferReaderTable
  /-- The transaction can have witnesses. -/
  enc : (r 6).setWidth 32 = 2#32
  /-- The length of the scratch buffer. -/
  len : r 9 = 8#64
  /-- Its capacity. -/
  cap : r 10 = 8#64

end BtcLean.Impl.ISA.X86.BtcdDecode
