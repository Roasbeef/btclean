import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # A new block with its reference record on x86-64

  Core keeps the block that it reads in an object of 128 bytes. The first 16 bytes count the
  references to the block, and the block begins behind them.

  Checked claims:
  * `BlankBlock` states the bytes of a new object. It has no proof of its own.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The object at `s` holds a record that counts references, with one reference, and behind it a
block without transactions whose fields are zero. -/
structure BlankBlock (p : Permissions) (s : Word) (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned (reads p) (writes p) 8 (s, 128)
  /-- The table of the functions of the class. -/
  table : readLE m s 8 = 16387568#64
  /-- The two counters are one. -/
  counts : readLE m (s + 8#64) 8 = 4294967297#64
  /-- The header, the vector of transactions and their memory are zero. -/
  fields : ∀ j < 13, readLE m (s + BitVec.ofNat 64 (16 + 8 * j)) 8 = 0#64
  /-- The block is not yet checked. -/
  flags : readLE m (s + 120#64) 3 = 0#64

end BtcLean.Impl.ISA.X86.Chain
