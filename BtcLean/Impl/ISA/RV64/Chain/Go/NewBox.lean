import BtcLean.Impl.ISA.RV64.Chain.Go.RawAt
import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt

/-!
  # A new btcutil.Tx structure

  The method Transactions fills in a structure for each transaction of a block. The
  structure lies in the memory `m`. The transaction and the stored bytes are inputs of
  the method.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize (Codec)

/-- The memory `m` has a structure for the transaction at `b`. Its caches are nil. -/
structure NewBox (G : Program) (S : Given) (m : Memory) (b : Word) (tx : Tx) : Prop where
  /-- The transaction. -/
  msg : TxAt G S (readLE m b 8) tx
  /-- The three pointers to cached values. -/
  id : readLE m (b + 8#64) 8 = 0#64
  /-- The second one. -/
  wid : readLE m (b + 16#64) 8 = 0#64
  /-- The third one. -/
  flag : readLE m (b + 24#64) 8 = 0#64
  /-- The slice of the stored bytes is nil, or it has the serialization. -/
  raw : (readLE m (b + 40#64) 8 = 0#64 ∧ readLE m (b + 48#64) 8 = 0#64) ∨
    ∃ cap, Text G S (readLE m (b + 40#64) 8) (Codec.encode tx) ∧
      readLE m (b + 40#64) 8 ≠ 0#64 ∧
      readLE m (b + 48#64) 8 = BitVec.ofNat 64 (Codec.encode tx).length ∧
      readLE m (b + 56#64) 8 = BitVec.ofNat 64 cap ∧ (Codec.encode tx).length ≤ cap ∧
      cap < 2 ^ 63

end BtcLean.Impl.ISA.RV64.Go
