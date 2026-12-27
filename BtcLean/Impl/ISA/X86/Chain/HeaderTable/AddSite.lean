import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.X86.Chain.HeaderTable.GrowthLibrary
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The conditions of the insertion into the header table on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the function needs. The table is at `h` and the new node at `x`. -/
structure AddSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (x fs : Word) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The guard and the library. -/
  host : Host p lib fs
  /-- The code. -/
  code : Linked p CoreIndexAMD64.image m
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))
  /-- The growth policy. -/
  growth : lib.Covers (growthLibrary p)
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4232#64, 4232)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. The return address belongs to it. -/
  stackTaken : H.Owned m (r 4 - 4232#64) 4240
  /-- The table. -/
  table : TableAt (user p) H h b n ks name m
  /-- There is room for one more node. -/
  more : ks.length + 1 < 2 ^ 22
  /-- The table is not on the stack. -/
  gap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (r 4 - 4232#64, 4240) q
  /-- The program may write the new node. -/
  own : Owned (reads p) (writes p) 8 (x, 200)
  /-- The node is a block. -/
  live : H.block m x 200
  /-- It is not on the stack. -/
  nodeStack : Apart (r 4 - 4232#64, 4240) (x, 200)
  /-- It is apart from the table. -/
  nodeGap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (x, 200) q
  /-- It holds a block hash. -/
  key : Spells (x + 8#64) (name x).bytes m
  /-- The table does not have this block hash. -/
  fresh : name x ∉ ks.map name
  /-- The first argument is the table. -/
  r7 : r 7 = h
  /-- The second one is the bucket. -/
  r6 : r 6 = BitVec.ofNat 64 (bucketOf n (name x))
  /-- The third one is the hash code. -/
  r2 : r 2 = hashCode (name x)
  /-- The fourth one is the node. -/
  r1 : r 1 = x
  /-- The last one is the number of new nodes. -/
  r8 : r 8 = 1#64
  /-- The allocator can grant a larger array. -/
  room : ∃ k, H.room m (k + units (8 * (4 * ks.length + 32)))

end BtcLean.Impl.ISA.X86.Chain
