import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.RV64.LegacyFrame
import BtcLean.Impl.ISA.Spend.BodySized

/-!
  # The memory facts of one RV64 calcSignatureHash call

  The routine reads the script, the opcode tables, the type descriptors and
  the transaction. This module states that all of them are inputs and what
  they hold.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Spend.TxRead (Spans Aligned Sized)

/-- The memory facts that hold during the whole call. -/
structure Env (p : Permissions) (H : GoHeap) (S : Digest.Service) (c : Call) (code : List UInt8)
    (m : Memory) : Prop where
  /-- The frame and the argument slots are in use, and a runtime call leaves
  them alone. -/
  area : Span (H.Safe c.sp m) c.sp 296
  /-- The whole stack counts as in use. -/
  whole : ∀ x : Word, H.floor ≤ x.toNat → x.toNat < c.sp.toNat → H.live m x
  /-- The stack bound of the goroutine. -/
  guard : Span (Input p H S c m) (c.thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE m (c.thread + 16) 8).toNat + S.depth ≤ c.sp.toNat
  /-- The byte that the hash functions set. -/
  mark : H.marks → H.Marked p c.thread (readLE m (c.thread + 16) 8).toNat
  /-- The script bytes belong to the caller. -/
  script : Span (Input p H S c m) c.src code.length
  /-- The script slice holds the script code. -/
  bytes : ∀ i (hi : i < code.length), m (c.src + word i) = code[i].toBitVec
  /-- The pointer to the opcode table. -/
  slot : Span (Input p H S c m) btcdRV64Slot 8
  /-- The opcode table. -/
  records : Span (Input p H S c m) btcdRV64OpcodesBase (256 * 32)
  /-- The table of success opcodes. -/
  hits : Span (Input p H S c m) btcdRV64SuccessBase 256
  /-- The opcode tables hold their initial values. -/
  tables : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- The write barrier flag. -/
  barrier : Span (Input p H S c m) btcdRV64Barrier 4 ∧ readLE m btcdRV64Barrier 4 = 0
  /-- The type descriptors. -/
  types : ∀ t ∈ types, Span (Input p H S c m) t.1 t.2.size ∧ Mapped t.1 t.2 m
  /-- The code. -/
  loaded : ∀ t ∈ texts, Span (H.Safe c.sp m) t.1 t.2.size ∧ Mapped t.1 t.2 m
  /-- The code and constants of the hash call. -/
  image : ∀ x, S.image x → Input p H S c m x ∧ m x = S.bytes x
  /-- The transaction. -/
  tx : Spans (Input p H S c m) m c.tx
  /-- Its parts are aligned. -/
  lined : Aligned m c.tx
  /-- Its scripts fit their capacities, and it is shorter than 1 GiB. -/
  sized : Sized m c.tx

end BtcLean.Impl.ISA.RV64.Legacy
