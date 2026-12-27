import BtcLean.Impl.ISA.RV64.Chain.Go.Text

/-!
  # The parts of a bytes.Buffer

  The type bytes.Buffer has a slice of bytes, the number of bytes that readers
  have taken, and one byte that the methods for single characters use.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Go

/-- The buffer at `b` has the storage at `d` with `len` bytes, of which `off`
have been read. The bytes `bs` are left. -/
structure BufferIs (G : Program) (S : Given) (m : Memory) (b d : Word) (len cap off : Nat)
    (bs : List UInt8) : Prop where
  /-- The storage. -/
  ptr : readLE m b 8 = d
  /-- Its length. -/
  length : readLE m (b + 8#64) 8 = BitVec.ofNat 64 len
  /-- Its capacity. -/
  space : readLE m (b + 16#64) 8 = BitVec.ofNat 64 cap
  /-- The number of bytes that have been read. -/
  done : readLE m (b + 24#64) 8 = BitVec.ofNat 64 off
  /-- The others are left. -/
  sum : off + bs.length = len
  /-- The capacity is large enough. -/
  fit : len ≤ cap
  /-- It is a Go int. -/
  small : cap < 2 ^ 63
  /-- No function changes the bytes that are left. -/
  text : Text G S (d + BitVec.ofNat 64 off) bs

end BtcLean.Impl.ISA.RV64.Decode
