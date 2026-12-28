import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.X86.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # A block header in the current memory of btcd on x86-64

  The function readBlockHeaderBuf fills a structure that later becomes an input
  of the rest of the program.

  Checked claims:

  * `HeaderIn.same`: writes to other places keep the header.
  * `HeaderIn.keep`: the structure in memory is a header for later functions.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Go (Given epoch)
open BtcLean.Impl.ISA.X86.Go Wide

/-- The structure at `a` has the fields of this header. -/
structure HeaderIn (m : Memory) (a : Word) (h : BlockHeader) : Prop where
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
  /-- The time zone is the local one. -/
  zone : readLE m (a + 88#64) 8 = localZone
  /-- The compact target. -/
  bits : readLE m (a + 96#64) 4 = BitVec.ofNat 64 h.bits.toNat
  /-- The nonce. -/
  nonce : readLE m (a + 100#64) 4 = BitVec.ofNat 64 h.nonce.toNat

/-- Writes to other places keep the header. -/
theorem HeaderIn.same {m heap : Memory} {a : Word} {h : BlockHeader} (at_ : HeaderIn m a h)
    (same : Same (a, 104) m heap) : HeaderIn heap a h where
  version := (same.read (by region)).trans at_.version
  previous := Symbolic.Bytes.same at_.previous h.prevBlockHash.property
    fun x hit => same x ((by region : Part (a + 4#64, 32) (a, 104)) x hit)
  root := Symbolic.Bytes.same at_.root h.merkleRoot.property
    fun x hit => same x ((by region : Part (a + 36#64, 32) (a, 104)) x hit)
  nanos := (same.read (by region)).trans at_.nanos
  time := (same.read (by region)).trans at_.time
  zone := (same.read (by region)).trans at_.zone
  bits := (same.read (by region)).trans at_.bits
  nonce := (same.read (by region)).trans at_.nonce

/-- The structure is a header for functions that may not change it. -/
theorem HeaderIn.keep {G : Program} {S : Given} {a : Word} {h : BlockHeader}
    (at_ : HeaderIn S.start a h) (shown : Shown (reads G.p) 8 (a, 104))
    (own : Within S.I (a, 104)) : HeaderAt G S a h where
  shown := shown
  own := own
  version := at_.version
  previous := by
    have size := h.prevBlockHash.property
    refine ⟨⟨Nat.mod_one _, ?_⟩, ?_, at_.previous⟩
    · rw [size]
      exact shown.read.field 4 32 (by dsimp only; omega)
    · rw [size]
      exact own.part (by region)
  root := by
    have size := h.merkleRoot.property
    refine ⟨⟨Nat.mod_one _, ?_⟩, ?_, at_.root⟩
    · rw [size]
      exact shown.read.field 36 32 (by dsimp only; omega)
    · rw [size]
      exact own.part (by region)
  nanos := at_.nanos
  time := at_.time
  zone := .inr at_.zone
  bits := at_.bits
  nonce := at_.nonce

end BtcLean.Impl.ISA.X86.BtcdDecode
