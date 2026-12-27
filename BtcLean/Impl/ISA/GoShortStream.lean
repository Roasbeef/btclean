import BtcLean.Impl.ISA.GoShortDigest

/-!
  # The digest records of SHA-1 and RIPEMD-160 between two calls

  Checked claims:
  * A digest does not depend on changes elsewhere.
  * A copy of a digest covers the same message.
-/

namespace BtcLean.Impl.ISA.GoShortDigest

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The digest at `d` covers the message, and its counts fit. -/
structure Stream (h : ShortHash) (m : Memory) (d : Word) (msg : List UInt8) : Prop where
  /-- The chaining words and the buffer. -/
  held : Held h m d msg
  /-- The number of bytes in the buffer. -/
  used : readLE m (d + 88#64) 8 = BitVec.ofNat 64 (msg.length % 64)
  /-- The number of all bytes. -/
  total : readLE m (d + 96#64) 8 = BitVec.ofNat 64 msg.length

variable {h : ShortHash} {m heap : Memory} {d : Word} {msg : List UInt8}

/-- A digest does not depend on changes elsewhere. -/
theorem Stream.changes {qs : List (Word × Nat)} (s : Stream h m d msg) (keep : Changes qs m heap)
    (gap : Clear qs d 104) : Stream h heap d msg where
  held := s.held.changes keep fun r mem i lt => gap r mem i (by omega)
  used := (keep.read (gap.field 88 8 (by decide))).trans s.used
  total := (keep.read (gap.field 96 8 (by decide))).trans s.total

/-- A copy of a digest covers the same message. -/
theorem Stream.copy {a : Word} (s : Stream h m d msg)
    (same : ∀ i < 104, heap (a + word i) = m (d + word i)) : Stream h heap a msg := by
  have read (off n : Nat) (fits : off + n ≤ 104) :
      readLE heap (a + word off) n = readLE m (d + word off) n := by
    refine Core.Sha.read_moved fun i lt => ?_
    have := same (off + i) (by omega)
    rwa [word, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
  exact ⟨s.held.copy fun i lt => same i (by omega), (read 88 8 (by decide)).trans s.used,
    (read 96 8 (by decide)).trans s.total⟩

end BtcLean.Impl.ISA.GoShortDigest
