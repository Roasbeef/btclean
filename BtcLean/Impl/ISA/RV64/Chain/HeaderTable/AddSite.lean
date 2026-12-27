import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.GrowthLibrary
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt

/-!
  # The conditions of the insertion into the header table on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

/-- What the function needs. The table is at `h` and the new node at `x`. -/
structure AddSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (x cell : Word) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreIndexRV64.image m
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary H)
  /-- `memset`. -/
  bytes : lib.Covers (byteLibrary p)
  /-- The growth policy. -/
  growth : lib.Covers (growthLibrary p)
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4240#64, 4240)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4240#64) 4240
  /-- The table. -/
  table : TableAt p H h b n ks name m
  /-- There is room for one more node. -/
  more : ks.length + 1 < 2 ^ 22
  /-- The table is not on the stack. -/
  gap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (r 2 - 4240#64, 4240) q
  /-- The program may write the new node. -/
  own : Owned p.readable p.writable 8 (x, 200)
  /-- The node is a block. -/
  live : H.block m x 200
  /-- It is not on the stack. -/
  nodeStack : Apart (r 2 - 4240#64, 4240) (x, 200)
  /-- It is apart from the table. -/
  nodeGap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (x, 200) q
  /-- It holds a block hash. -/
  key : Spells (x + 8#64) (name x).bytes m
  /-- The table does not have this block hash. -/
  fresh : name x ∉ ks.map name
  /-- The first argument is the table. -/
  r10 : r 10 = h
  /-- The second one is the bucket. -/
  r11 : r 11 = BitVec.ofNat 64 (bucketOf n (name x))
  /-- The third one is the hash code. -/
  r12 : r 12 = hashCode (name x)
  /-- The fourth one is the node. -/
  r13 : r 13 = x
  /-- The last one is the number of new nodes. -/
  r14 : r 14 = 1#64
  /-- The allocator can grant a larger array. -/
  room : ∃ k, H.room m (k + units (8 * (4 * ks.length + 32)))

end BtcLean.Impl.ISA.RV64.Chain
