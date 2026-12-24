import BtcLean.Impl.ISA.RV64.WireSpot

/-!
  # The saved arguments of the transaction serializer on RV64

  btcEncode keeps its arguments in the spill area of its caller. The nested
  writers use only the lowest 64 bytes of its frame.

  Checked claims:
  * The arguments stay in place while the spill area keeps its values.
-/

namespace BtcLean.Impl.ISA.RV64.Wire

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The arguments that the serializer saved. The transaction is at `tx`. -/
structure Args (S : Spot) (tx : Word) (m : Memory) : Prop where
  /-- The transaction. -/
  tx : readLE m (S.sp + 120) 8 = tx
  /-- The method table of the writer. -/
  table : readLE m (S.sp + 128) 8 = S.tab
  /-- The digest. -/
  digest : readLE m (S.sp + 136) 8 = S.d
  /-- The encoding without witness data. -/
  mode : readLE m (S.sp + 148) 4 = 1
  /-- The shared buffer. -/
  buffer : readLE m (S.sp + 152) 8 = S.b
  /-- The length of the buffer. -/
  len : readLE m (S.sp + 160) 8 = 8
  /-- The capacity of the buffer. -/
  cap : readLE m (S.sp + 168) 8 = 8

variable {S : Spot} {tx : Word} {m heap : Memory}

/-- The arguments stay in place when the spill area keeps its values. -/
theorem Args.kept (h : Args S tx m) (same : ∀ off w, 120 ≤ off → off + w ≤ 176 →
    readLE heap (S.sp + word off) w = readLE m (S.sp + word off) w) : Args S tx heap where
  tx := (same 120 8 (by decide) (by decide)).trans h.tx
  table := (same 128 8 (by decide) (by decide)).trans h.table
  digest := (same 136 8 (by decide) (by decide)).trans h.digest
  mode := (same 148 4 (by decide) (by decide)).trans h.mode
  buffer := (same 152 8 (by decide) (by decide)).trans h.buffer
  len := (same 160 8 (by decide) (by decide)).trans h.len
  cap := (same 168 8 (by decide) (by decide)).trans h.cap

end BtcLean.Impl.ISA.RV64.Wire
