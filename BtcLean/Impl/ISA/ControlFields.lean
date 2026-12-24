import BtcLean.Impl.ISA.SliceArg

/-!
  # The parsed control block of btcd in memory

  btcd parses a BIP341 control block into a structure of 56 bytes. It holds the
  internal key as a slice, the parity of the output key, the leaf version and
  the nodes of the Merkle path as one slice.

  Checked claims:
  * The predicate gives the offset of each field.
  * A field may be read, and a routine that treats the structure as an input
    reads the same value at any time.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The structure at `src` holds the parts of a control block. -/
structure ControlFields (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (src : Word)
    (key proof : List UInt8) (odd : Bool) (kind : UInt8) : Prop where
  /-- The structure may be read, and it lies outside the stack of the call. -/
  source : Source p H a m src 56
  /-- The structure is aligned. -/
  line : src.toNat % 8 = 0
  /-- The internal key. -/
  key : SliceArg p H a m (readLE m src 8) (readLE m (src + word 8) 8) (readLE m (src + word 16) 8)
    key
  /-- The slice of the key has a pointer. -/
  some : readLE m src 8 ≠ 0
  /-- The parity of the output key. -/
  parity : m (src + word 24) = if odd then 1 else 0
  /-- The leaf version. -/
  leaf : UInt8.ofBitVec (m (src + word 25)) = kind
  /-- The nodes of the path. -/
  proof : SliceArg p H a m (readLE m (src + word 32) 8) (readLE m (src + word 40) 8)
    (readLE m (src + word 48) 8) proof

end BtcLean.Impl.ISA
