import BtcLean.Impl.ISA.RV64.HashDriverRun
import BtcLean.Impl.ISA.RV64.HashService
import BtcLean.Impl.ISA.RV64.WireClosure

/-!
  # The resources of the RV64 double hash

  calcSignatureHash sees the double hash as one call with a stack depth, a
  heap fee and a linked image. This module states what these must cover:
  DoubleHashRaw, the signing closure, the transaction serializer and the
  runtime calls that they make.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

/-- The code that computes a double hash of a signing copy. -/
def codeParts : List (Word × Array (BitVec 8)) := HashDriver.texts ++ Wire.closureTexts

/-- The constants that this code reads. -/
def constantParts : List (Word × Array (BitVec 8)) := HashDriver.constants ++ Wire.closureTables

/-- The service covers the machine code of the double hash. A library call may
use `e` bytes of stack and take `fee` from the heap. -/
structure Covers (p : Permissions) (H : GoHeap) (S : Service) (e fee : Nat) : Prop where
  /-- The frames of the double hash and of the serializer fit below the
  caller. -/
  deep : e + 624 ≤ S.depth
  /-- The fee pays for the digest, the two sums and the buffers. -/
  fee : H.charge 120 + fee + (H.charge 8 + H.charge 4) + fee ≤ S.fee
  /-- The fee is not zero. -/
  some : 0 < S.fee
  /-- The code is executable and lies in the image. -/
  code : ∀ t ∈ codeParts, TextAccess p t.1 t.2.size ∧ Span S.image t.1 t.2.size ∧
    Mapped t.1 t.2 S.bytes
  /-- The constants lie in the image. -/
  constants : ∀ t ∈ constantParts, Span S.image t.1 t.2.size ∧ Mapped t.1 t.2 S.bytes
  /-- The word that points to the pool of small buffers lies in the image. -/
  cell : Span S.image btcdRV64BinarySerializer 8

end BtcLean.Impl.ISA.RV64.Digest
