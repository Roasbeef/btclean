import BtcLean.Impl.ISA.RV64.WireSpot
import BtcLean.Impl.ISA.Spend.BodyAligned
import BtcLean.Impl.ISA.Spend.BodyFull

/-!
  # The transaction that the RV64 wire writers read

  The writers never store to the transaction, so its facts are about the
  memory at the entry.

  Checked claims:
  * The low half of a word is the number in its first four bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend
open BtcLean.Serialize

/-- The transaction at `tx` can be read, stays in place and has a short
serialization. -/
structure Tx (p : Permissions) (S : Spot) (tx : Word) : Prop where
  /-- Every byte can be read and is an input of the call. -/
  spans : TxRead.Spans (fun x => p.readable x ∧ S.I x) S.start tx
  /-- The header, the tables and the records are aligned. -/
  lined : TxRead.Aligned S.start tx
  /-- The scripts have sufficient capacities. -/
  full : TxRead.Full S.start tx
  /-- The serialization is shorter than 4 GiB. -/
  short : (Codec.encode (TxRead.body S.start tx)).length < 2 ^ 32

/-- The low half of a word is the first four bytes. -/
theorem low_word (m : Memory) (a : Word) :
    (readLE m a 4).truncate 32 = (readLE m a 8).truncate 32 := by
  simp only [readLE]
  bv_decide

end BtcLean.Impl.ISA.RV64.Wire
