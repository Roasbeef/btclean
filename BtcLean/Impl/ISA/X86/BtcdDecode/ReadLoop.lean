import BtcLean.Impl.ISA.BlockImages.BtcdDecodeAMD64
import BtcLean.Impl.ISA.RV64.Decode.BufferAt
import BtcLean.Impl.ISA.Symbolic.ByteStrings
import BtcLean.Impl.ISA.X86.BtcdDecode.Tables
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The loop of io.ReadAtLeast in btcd on x86-64

  The function calls the method Read until it has enough bytes or gets an error.

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.RV64.Decode (BufferAt)
open BtcLean.Impl.ISA.X86.Go Wide

/-- The function was entered with the registers `r` and the memory `m`. It is at the
head of its loop. It has read `j` of `n` bytes, and the last call has returned an
error with the method table `err`. The bytes `bs.drop j` are left. -/
structure ReadLoop (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (n : Nat)
    (bs : List UInt8) (j : Nat) (err : Word) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The function is running. -/
  now : Now G.base S ⟨r 4, [(r 4 + 8#64, 48), (r 3, 40), (r 1, n)], 0, m⟩
    (r 4 + 18446744073709551544#64) (G.deep + 56)
    [(r 4 + 18446744073709551544#64, 72), (r 4 + 8#64, 48), (r 3, 40), (r 1, n)]
    [(r 4 + 18446744073709551544#64, 72), (r 4 + 8#64, 48), (r 3, 40), (r 1, n), (r 4, 8)] [] 0
    heap
  /-- The code is loaded. -/
  code : Linked G.p BtcdDecodeAMD64.image heap
  /-- The registers and the saved words. -/
  mid : Midway G 64 r m u heap
  /-- The number of bytes that it has read. -/
  done : u 2 = BitVec.ofNat 64 j
  /-- The method table of the error. -/
  err : u 9 = err
  /-- The reader. -/
  table : u 0 = bufferReaderTable
  /-- Its object. -/
  self : u 3 = r 3
  /-- The destination. -/
  dest : u 1 = r 1
  /-- Its length. -/
  len : u 7 = BitVec.ofNat 64 n
  /-- Its capacity. -/
  cap : u 6 = r 6
  /-- The number of bytes that the caller wants. -/
  want : u 8 = BitVec.ofNat 64 n
  /-- The copies of these values on the stack. -/
  spilled : readLE heap (r 4 + 8#64) 8 = bufferReaderTable ∧ readLE heap (r 4 + 16#64) 8 = r 3 ∧
    readLE heap (r 4 + 24#64) 8 = r 1 ∧ readLE heap (r 4 + 32#64) 8 = BitVec.ofNat 64 n ∧
    readLE heap (r 4 + 40#64) 8 = r 6 ∧ readLE heap (r 4 + 48#64) 8 = BitVec.ofNat 64 n
  /-- The bytes that are left. -/
  buffer : BufferAt G.base S heap (r 3) (bs.drop j)
  /-- The bytes that it has read. -/
  bytes : Symbolic.Bytes heap (r 1) (bs.take j)

end BtcLean.Impl.ISA.X86.BtcdDecode
