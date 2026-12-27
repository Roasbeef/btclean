import BtcLean.Impl.ISA.RV64.Parse.PairAt
import BtcLean.Impl.ISA.X86.Parse.ReaderSite

/-!
  # The memory that a reader may use on x86-64

  Checked claims: none. The module states the needs.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- The ranges of the caller are in use when the reader starts in the memory
`m`. -/
structure ReaderOwns {p : Permissions} (H : Heap (UserData p)) (r : Nat → Word) (a b o : Word)
    (size deep full fill : Nat) (m : Memory) : Prop where
  /-- The stack. -/
  stack : H.Owned m (r 4 - BitVec.ofNat 64 deep) full
  /-- The object. -/
  object : H.Owned m o fill
  /-- The stream. -/
  stream : H.Owned m a 32
  /-- Its bytes. -/
  bytes : H.Owned m b size
  /-- The argument. -/
  pair : H.Owned m (r 7) 16

end BtcLean.Impl.ISA.X86.Parse
