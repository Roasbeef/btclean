import BtcLean.Impl.ISA.RV64.Parse.PairAt
import BtcLean.Impl.ISA.RV64.Parse.ReaderSite

/-!
  # The memory that a reader may use on RV64

  Checked claims: none. The module states the needs.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open CoreSpend (Data)
open Wide

/-- The ranges of the caller are in use when the reader starts in the memory
`m`. -/
structure ReaderOwns {p : Permissions} (H : Heap (Data p)) (r : Nat → Word) (a b o : Word)
    (size deep fill : Nat) (m : Memory) : Prop where
  /-- The stack. -/
  stack : H.Owned m (r 2 - BitVec.ofNat 64 deep) deep
  /-- The object. -/
  object : H.Owned m o fill
  /-- The stream. -/
  stream : H.Owned m a 32
  /-- Its bytes. -/
  bytes : H.Owned m b size
  /-- The argument. -/
  pair : H.Owned m (r 10) 16

end BtcLean.Impl.ISA.RV64.Parse
