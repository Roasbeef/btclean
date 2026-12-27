import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Decode.Chunk

/-!
  # A chunk in memory

  The slice header of a chunk never changes.

  Checked claims:

  * `ChunkAt.same`: writes to other places keep the chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The slice header of the chunk has its address and its size. Its class is `i`. -/
structure ChunkAt (G : Program) (m : Memory) (c : Chunk) (i : Nat) : Prop where
  /-- There are four classes. -/
  few : i < 4
  /-- The class gives the size. -/
  size : c.size = chunkSize i
  /-- The program may write the header. -/
  box : Owned G.p.readable G.p.writable 8 (c.box, 24)
  /-- The program may write the array. -/
  data : Owned G.p.readable G.p.writable 1 (c.data, c.size)
  /-- The address of the array. -/
  ptr : readLE m c.box 8 = c.data
  /-- Its length. -/
  len : readLE m (c.box + 8#64) 8 = BitVec.ofNat 64 c.size
  /-- Its capacity. -/
  cap : readLE m (c.box + 16#64) 8 = BitVec.ofNat 64 c.size

/-- Writes to other places keep the chunk. -/
theorem ChunkAt.same {G : Program} {m heap : Memory} {c : Chunk} {i : Nat} (h : ChunkAt G m c i)
    (same : Same (c.box, 24) m heap) : ChunkAt G heap c i :=
  { h with
    ptr := (same.read (by region)).trans h.ptr
    len := (same.read (by region)).trans h.len
    cap := (same.read (by region)).trans h.cap }

/-- A chunk has at most 4 MiB. -/
theorem ChunkAt.size_le {G : Program} {m : Memory} {c : Chunk} {i : Nat} (h : ChunkAt G m c i) :
    c.size ≤ 4194304 := by
  have few := h.few
  rw [h.size]
  interval_cases i <;> decide

end BtcLean.Impl.ISA.RV64.Decode
