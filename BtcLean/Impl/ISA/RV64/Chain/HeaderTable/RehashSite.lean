import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt

/-!
  # The conditions of the function that enlarges the header table on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- What the function needs. The table at `h` gets `n'` buckets. -/
structure RehashSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (n' : Nat) (cell : Word) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreIndexRV64.image m
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- `memset`. -/
  bytes : lib.Covers (byteLibrary p)
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4160#64, 4160)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4160#64) 4160
  /-- The table. -/
  table : TableAt p H h b n ks name m
  /-- The table is not on the stack. -/
  gap : ∀ q ∈ tableParts h b n ks, Apart (r 2 - 4160#64, 4160) q
  /-- The table is the first argument. -/
  r10 : r 10 = h
  /-- The number of buckets is the second one. -/
  r11 : r 11 = BitVec.ofNat 64 n'
  /-- The new table does not use the word of the object. -/
  many : 2 ≤ n'
  /-- The number of buckets has a bound. -/
  dense : n' ≤ 4 * ks.length + 32
  /-- The allocator can grant the array. -/
  room : ∃ k, H.room m (k + units (8 * n'))

end BtcLean.Impl.ISA.RV64.Chain
