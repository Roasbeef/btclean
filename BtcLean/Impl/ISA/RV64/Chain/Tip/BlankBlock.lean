import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # A block object that the program has just created in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The block at `s` holds a record that counts references, with one reference, and behind it a
block without transactions. The function that reads a block clears all other fields first. -/
structure BlankBlock (p : Permissions) (s : Word) (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (s, 168)
  /-- The table of the functions of the class. -/
  table : readLE m s 8 = 13505664#64
  /-- The lock of the record is free. -/
  lock : ∀ j < 5, readLE m (s + BitVec.ofNat 64 (8 + 8 * j)) 8 = 0#64
  /-- The two counters are one. -/
  counts : readLE m (s + 48#64) 8 = 4294967297#64
  /-- The vector of transactions is empty and has no memory. -/
  empty : ∀ j < 3, readLE m (s + BitVec.ofNat 64 (136 + 8 * j)) 8 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
