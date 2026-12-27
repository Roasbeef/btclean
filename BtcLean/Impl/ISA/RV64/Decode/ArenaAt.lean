import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Decode.Arena

/-!
  # A script buffer in memory

  The structure scriptArena of btcd has 72 bytes: the slice of pointers to the
  chunks, the slice of the current chunk, the offset, the number of bytes in use
  and a flag. The flag is set after the release.

  Checked claims:

  * `ArenaAt.same`: writes to other places keep the script buffer.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The most bytes that one transaction can take from a script buffer. -/
abbrev arenaLimit : Nat := 4194304

/-- The structure at `a` has these values. -/
structure ArenaAt (G : Program) (m : Memory) (a : Word) (s : Arena) : Prop where
  /-- The program may write the structure. -/
  self : Owned G.p.readable G.p.writable 8 (a, 72)
  /-- The program may write the array. -/
  slots : Owned G.p.readable G.p.writable 8 (s.array, 8 * s.room)
  /-- The array is small. -/
  few : s.room ≤ 1024
  /-- All pointers fit. -/
  fit : s.chunks.length ≤ s.room
  /-- The address of the array. -/
  ptr : readLE m a 8 = s.array
  /-- The number of chunks. -/
  count : readLE m (a + 8#64) 8 = BitVec.ofNat 64 s.chunks.length
  /-- The capacity of the array. -/
  cap : readLE m (a + 16#64) 8 = BitVec.ofNat 64 s.room
  /-- The array has the addresses of the chunks. -/
  items : ∀ i, ∀ h : i < s.chunks.length,
    readLE m (s.array + BitVec.ofNat 64 (8 * i)) 8 = s.chunks[i].box
  /-- The bytes of the current chunk. -/
  data : readLE m (a + 24#64) 8 = s.data
  /-- Its size. -/
  len : readLE m (a + 32#64) 8 = BitVec.ofNat 64 s.size
  /-- Its capacity. -/
  space : readLE m (a + 40#64) 8 = BitVec.ofNat 64 s.size
  /-- The offset of the free part. -/
  off : readLE m (a + 48#64) 8 = BitVec.ofNat 64 s.off
  /-- The number of bytes in use. -/
  used : readLE m (a + 56#64) 8 = BitVec.ofNat 64 s.used
  /-- The script buffer was not released. -/
  alive : readLE m (a + 64#64) 1 = 0#64
  /-- The current chunk is the last one. -/
  last : s.chunks = [] ∧ s.size = 0 ∨ ∃ b, s.chunks.getLast? = some ⟨b, s.data, s.size⟩
  /-- The sizes grow. -/
  climbs : Climbs s.chunks
  /-- The offset is inside the current chunk. -/
  inside : s.off ≤ s.size
  /-- All bytes in front of it are in use. -/
  low : s.off ≤ s.used
  /-- There is a limit. -/
  most : s.used ≤ arenaLimit

/-- Writes to other places keep the script buffer. -/
theorem ArenaAt.same {G : Program} {m heap : Memory} {a : Word} {s : Arena} (h : ArenaAt G m a s)
    (one : Same (a, 72) m heap) (two : Same (s.array, 8 * s.room) m heap) :
    ArenaAt G heap a s :=
  { h with
    ptr := (one.read (by region)).trans h.ptr
    count := (one.read (by region)).trans h.count
    cap := (one.read (by region)).trans h.cap
    items := fun i lt => (two.read (by
      have := h.fit
      region)).trans (h.items i lt)
    data := (one.read (by region)).trans h.data
    len := (one.read (by region)).trans h.len
    space := (one.read (by region)).trans h.space
    off := (one.read (by region)).trans h.off
    used := (one.read (by region)).trans h.used
    alive := (one.read (by region)).trans h.alive }

end BtcLean.Impl.ISA.RV64.Decode
