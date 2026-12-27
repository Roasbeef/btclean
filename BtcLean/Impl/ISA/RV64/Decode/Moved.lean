import BtcLean.Impl.ISA.RV64.Decode.CutAny
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # A script that was moved to its own memory

  A cell is the address of a slice with the bytes that it has.

  Checked claims:

  * `Moved.same`: stores to other places keep a slice and its bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The slice of the cell has its bytes at offset `o` of the array at `Z`. An empty slice
points to the start of the array. -/
structure Moved (heap : Memory) (Z : Word) (o : Nat) (c : Word × List UInt8) : Prop where
  /-- The address. -/
  ptr : readLE heap c.1 8 = if c.2.length = 0 then Z else Z + BitVec.ofNat 64 o
  /-- The length. -/
  len : readLE heap (c.1 + 8#64) 8 = BitVec.ofNat 64 c.2.length
  /-- The capacity. -/
  cap : readLE heap (c.1 + 16#64) 8 = BitVec.ofNat 64 c.2.length
  /-- The bytes. -/
  bytes : Symbolic.Bytes heap (Z + BitVec.ofNat 64 o) c.2

variable {m heap : Memory} {Z : Word} {o : Nat} {c : Word × List UInt8}

/-- Stores to other places keep a slice and its bytes. -/
theorem Moved.same (h : Moved m Z o c) (one : Same (c.1, 24) m heap)
    (two : Same (Z + BitVec.ofNat 64 o, c.2.length) m heap) : Moved heap Z o c where
  ptr := (one.read (by region)).trans h.ptr
  len := (one.read (by region)).trans h.len
  cap := (one.read (by region)).trans h.cap
  bytes := Symbolic.Bytes.same h.bytes rfl two

end BtcLean.Impl.ISA.RV64.Decode
