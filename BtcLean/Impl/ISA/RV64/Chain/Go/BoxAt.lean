import BtcLean.Impl.ISA.BlockRules.Encoding
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt

/-!
  # A transaction of a block in btcd's memory

  The structure btcutil.Tx has 64 bytes: a pointer to the wire.MsgTx, pointers to
  the cached id, to the cached id with witnesses and to the cached answer of
  HasWitness, the index in the block and the slice of the stored serialization.
  This module describes the parts that no function changes. A block from the
  network has the stored bytes, and a block that btcd has built has a nil slice.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize (Codec)

/-- The slice header at `a` has these bytes and is not nil. -/
structure RawAt (G : Program) (S : Given) (a : Word) (bytes : List UInt8) (cap : Nat) : Prop where
  /-- The bytes. -/
  text : Text G S (readLE S.start a 8) bytes
  /-- The pointer is not nil. -/
  some : readLE S.start a 8 ≠ 0#64
  /-- The length. -/
  len : readLE S.start (a + 8#64) 8 = BitVec.ofNat 64 bytes.length
  /-- The capacity. -/
  space : readLE S.start (a + 16#64) 8 = BitVec.ofNat 64 cap
  /-- The length is at most the capacity. -/
  fit : bytes.length ≤ cap
  /-- The capacity is a Go int. -/
  small : cap < 2 ^ 63

/-- The structure at `b` has this transaction. -/
structure BoxAt (G : Program) (S : Given) (b : Word) (tx : Tx) : Prop where
  /-- The structure can be read. -/
  shown : Shown G.p.readable 8 (b, 64)
  /-- The caches can be written. -/
  cells : Owned G.p.readable G.p.writable 8 (b + 8#64, 24)
  /-- No function changes the pointer to the transaction. -/
  own : Within S.I (b, 8)
  /-- No function changes the index and the slice of the stored bytes. -/
  own' : Within S.I (b + 32#64, 32)
  /-- The transaction. -/
  msg : TxAt G S (readLE S.start b 8) tx
  /-- The slice is nil, or it has the serialization. -/
  raw : (readLE S.start (b + 40#64) 8 = 0#64 ∧ readLE S.start (b + 48#64) 8 = 0#64) ∨
    ∃ cap, RawAt G S (b + 40#64) (Codec.encode tx) cap

end BtcLean.Impl.ISA.RV64.Go
