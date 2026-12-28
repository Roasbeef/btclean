import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.Symbolic.Solve
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt

/-!
  # A block header that btcd builds on x86-64

  A header that a function has just built lies in memory of the run, not in the inputs.

  Checked claims:
  * `HeaderWords.copy`: a copy has the same fields.
  * `HeaderWords.same`: the fields stay while the memory does.
  * `HeaderWords.header`: once no function changes the object it is a header.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given epoch keep_within)
open BtcLean.Impl.ISA.Symbolic BtcLean.Consensus
open Wide

/-- The structure at `a` holds the header `h`. Its time is in the local time zone. -/
structure HeaderWords (m : Memory) (a : Word) (h : BlockHeader) : Prop where
  /-- The version. -/
  version : readLE m a 4 = BitVec.ofNat 64 h.version.toNat
  /-- The hash of the previous block. -/
  previous : Symbolic.Bytes m (a + 4#64) h.prevBlockHash.bytes
  /-- The merkle root. -/
  root : Symbolic.Bytes m (a + 36#64) h.merkleRoot.bytes
  /-- The time has no nanoseconds. -/
  nanos : readLE m (a + 72#64) 8 = 0#64
  /-- The seconds of the time. -/
  time : readLE m (a + 80#64) 8 = BitVec.ofNat 64 (h.time.toNat + epoch)
  /-- The time zone. -/
  zone : readLE m (a + 88#64) 8 = localZone
  /-- The compact target. -/
  bits : readLE m (a + 96#64) 4 = BitVec.ofNat 64 h.bits.toNat
  /-- The nonce. -/
  nonce : readLE m (a + 100#64) 4 = BitVec.ofNat 64 h.nonce.toNat

variable {G : Program} {S : Given} {m heap : Memory} {a b : Word} {h : BlockHeader}

private theorem part (copy : Copy m heap a b 104) (k : Nat) {i : Nat} (le : k + i ≤ 104) :
    Copy m heap (a + BitVec.ofNat 64 k) (b + BitVec.ofNat 64 k) i := fun j lt => by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact copy _ (by omega)

/-- A copy has the same fields. -/
theorem HeaderWords.copy (head : HeaderWords m b h) (copy : Copy m heap a b 104) :
    HeaderWords heap a h where
  version := (read_copied fun i lt => copy i (by omega)).trans head.version
  previous := head.previous.copy h.prevBlockHash.2.le (part copy 4 (by decide))
  root := head.root.copy h.merkleRoot.2.le (part copy 36 (by decide))
  nanos := (read_copied (part copy 72 (by decide))).trans head.nanos
  time := (read_copied (part copy 80 (by decide))).trans head.time
  zone := (read_copied (part copy 88 (by decide))).trans head.zone
  bits := (read_copied (part copy 96 (by decide))).trans head.bits
  nonce := (read_copied (part copy 100 (by decide))).trans head.nonce

/-- Unchanged memory keeps the fields. -/
theorem HeaderWords.same (head : HeaderWords m a h) (same : Same (a, 104) m heap) :
    HeaderWords heap a h :=
  head.copy fun _ lt => same _ (hits_offset lt)

/-- The object is a header once no function changes it any more. -/
theorem HeaderWords.header (head : HeaderWords m a h) (shown : Shown (reads G.p) 8 (a, 104)) :
    HeaderAt G (S.keep m [(a, 104)]) a h := by
  have own : Within (S.keep m [(a, 104)]).I (a, 104) := keep_within (.head _)
  refine ⟨shown, own, head.version, ⟨?_, ?_, head.previous⟩, ⟨?_, ?_, head.root⟩, head.nanos,
    head.time, .inr head.zone, head.bits, head.nonce⟩
  · rw [h.prevBlockHash.2]
    exact (by region : Shown (reads G.p) 1 (a + 4#64, 32))
  · rw [h.prevBlockHash.2]
    exact own.part (by region)
  · rw [h.merkleRoot.2]
    exact (by region : Shown (reads G.p) 1 (a + 36#64, 32))
  · rw [h.merkleRoot.2]
    exact own.part (by region)

end BtcLean.Impl.ISA.X86.Go
