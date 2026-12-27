import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Decode.BufferAt

/-!
  # The loop of io.ReadAtLeast in btcd on RV64

  The function calls the method Read until it has enough bytes or gets an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The method table of `*bytes.Buffer` as an `io.Reader`. -/
abbrev bufferReaderTable : Word := 0x5d5760#64

/-- The function was entered with the registers `r` and the memory `m`. It is at the
head of its loop. It has read `j` of `n` bytes, and the last call has returned the
error `err`. The bytes `rest` are left. -/
structure ReadLoop (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (n : Nat)
    (bs : List UInt8) (j : Nat) (err : Word) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The function is running. -/
  now : Now G S ⟨r 2, [(r 2 + 8#64, 48), (r 11, 40), (r 12, n)], 0, m⟩
    (r 2 + 18446744073709551552#64) (G.deep + 48)
    [(r 2 + 18446744073709551552#64, 64), (r 2 + 8#64, 48), (r 11, 40), (r 12, n)]
    [(r 2 + 18446744073709551552#64, 64), (r 2 + 8#64, 48), (r 11, 40), (r 12, n)] [] 0 heap
  /-- The code is loaded. -/
  code : Linked G.p BtcdDecodeRV64.image heap
  /-- The return address. -/
  back : readLE heap (r 2 + 18446744073709551552#64) 8 = r 1
  /-- The stack pointer. -/
  top : u 2 = r 2 + 18446744073709551552#64
  /-- The goroutine. -/
  thread : u 27 = G.thread
  /-- The number of bytes that it has read. -/
  done : u 5 = BitVec.ofNat 64 j
  /-- The error. -/
  err : u 6 = err
  /-- The reader. -/
  table : u 10 = bufferReaderTable
  /-- Its object. -/
  self : u 11 = r 11
  /-- The destination. -/
  dest : u 12 = r 12
  /-- Its length. -/
  len : u 13 = BitVec.ofNat 64 n
  /-- Its capacity. -/
  cap : u 14 = r 14
  /-- The number of bytes that the caller wants. -/
  want : u 15 = BitVec.ofNat 64 n
  /-- The copies of these values on the stack. -/
  spilled : readLE heap (r 2 + 8#64) 8 = bufferReaderTable ∧ readLE heap (r 2 + 16#64) 8 = r 11 ∧
    readLE heap (r 2 + 24#64) 8 = r 12 ∧ readLE heap (r 2 + 32#64) 8 = BitVec.ofNat 64 n ∧
    readLE heap (r 2 + 40#64) 8 = r 14 ∧ readLE heap (r 2 + 48#64) 8 = BitVec.ofNat 64 n
  /-- The bytes that are left. -/
  buffer : BufferAt G S heap (r 11) (bs.drop j)
  /-- The bytes that it has read. -/
  bytes : Symbolic.Bytes heap (r 12) (bs.take j)

end BtcLean.Impl.ISA.RV64.Decode
