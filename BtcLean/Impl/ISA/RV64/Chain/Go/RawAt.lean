import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # A stored byte string of a Go program

  A slice that is nil and a slice of length zero have different pointers. This module
  describes a slice that is not nil. No function changes its header and its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word readLE)

/-- The slice header at `a` has these bytes and is not nil. -/
structure RawAt (G : Program) (S : Given) (a : Word) (bytes : List UInt8) (cap : Nat) : Prop where
  /-- The bytes. -/
  text : Text G S (readLE S.start a 8) bytes
  /-- The pointer is not nil. -/
  some : readLE S.start a 8 ≠ 0#64
  /-- The length. -/
  len : readLE S.start (a + 8#64) 8 = BitVec.ofNat 64 bytes.length
  /-- The capacity. -/
  space : readLE S.start (a + 16#64) 8 = BitVec.ofNat 64 cap
  /-- The length is at most the capacity. -/
  fit : bytes.length ≤ cap
  /-- The capacity is a Go int. -/
  small : cap < 2 ^ 63

end BtcLean.Impl.ISA.RV64.Go
