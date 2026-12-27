import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # The place of a stream in Core on RV64

  The object of a `DataStream` has 32 bytes, and its vector has one block. The
  program may use the object and may read the block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The largest message that Core accepts from a peer. -/
def streamLimit : Nat := 4000000

/-- The place of a stream: the object at `a` and its block of `size` bytes at `b`. -/
structure StreamBlock (p : Permissions) (a b : Word) (size : Nat) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (a, 32)
  /-- It may read the block. -/
  data : Shown p.readable 1 (b, size)
  /-- The object is not in the block. -/
  off : Apart (a, 32) (b, size)
  /-- The size of a message is limited. -/
  small : size ≤ streamLimit

end BtcLean.Impl.ISA.RV64.Parse
