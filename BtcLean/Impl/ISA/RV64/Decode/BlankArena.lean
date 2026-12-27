import BtcLean.Impl.ISA.RV64.Chain.Go.Given
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # A script buffer without chunks

  The structure scriptArena of btcd has 72 bytes. It starts with a slice of
  pointers to the chunks. The slice at 24 is the current chunk, the word at 48
  is the offset of its free part, and the word at 56 counts all bytes that are in
  use.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The structure at `a` has no chunks. Its array at `d` has room for `cap` pointers. -/
structure BlankArena (G : Program) (m : Memory) (a d : Word) (cap : Nat) : Prop where
  /-- The program may write the structure. -/
  self : Owned G.p.readable G.p.writable 8 (a, 72)
  /-- The program may write the array. -/
  array : Owned G.p.readable G.p.writable 8 (d, 8 * cap)
  /-- The array is small. -/
  few : cap ≤ 1024
  /-- The address of the array. -/
  ptr : readLE m a 8 = d
  /-- There are no chunks. -/
  count : readLE m (a + 8#64) 8 = 0#64
  /-- The capacity. -/
  room : readLE m (a + 16#64) 8 = BitVec.ofNat 64 cap
  /-- The current chunk is empty. -/
  len : readLE m (a + 32#64) 8 = 0#64
  /-- It has no capacity. -/
  space : readLE m (a + 40#64) 8 = 0#64
  /-- Nothing is in use. -/
  off : readLE m (a + 48#64) 8 = 0#64

end BtcLean.Impl.ISA.RV64.Decode
