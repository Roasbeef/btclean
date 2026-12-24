import BtcLean.Impl.ISA.RV64.LegacySource

/-!
  # The edited transaction that the hash call receives

  The copy decodes to the transaction that the legacy hash signs. The hash
  call may read every byte of it, and Go can load whole words from it.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (strippedScript)
open BtcLean.Impl.ISA.Spend.TxRead (count entry Spans Aligned Full)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {H : GoHeap} {S : Digest.Service} {c : Call} {code : List UInt8}
  {method : UInt8} {m heap : Memory} {ptr len cap x : Word} {s t : State} {b : Spend.CopyBlocks}
  {q j : Nat}

/-- The edited copy at the allocation of the result. -/
structure Work (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (tx : TxBody)
    (m : Memory) : Prop where
  /-- It decodes to the transaction that is signed. -/
  body : Spend.TxRead.body m c.work = tx
  /-- All its bytes stay in place until the hash is computed. -/
  spans : Spans (Held p H S c m) m c.work
  /-- It is aligned. -/
  lined : Aligned m c.work
  /-- Its scripts fit their capacities. -/
  full : Full m c.work
  /-- Its serialization is shorter than 4 GiB. -/
  short : (Codec.encode tx).length < 2 ^ 32

end BtcLean.Impl.ISA.RV64.Legacy
