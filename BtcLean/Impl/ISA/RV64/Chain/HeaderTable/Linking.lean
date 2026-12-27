import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.AddFrame
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkSpace

/-!
  # The state before a new node becomes part of the header table on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The node at `x` has its hash code. The table with the array at `b` for `n` buckets does
not have the node yet. -/
structure Linking (p : Permissions) (lib : Library) (H : Heap (Data p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (x cell : Word) (r u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The frame. -/
  frame : AddFrame p lib cell r heap
  /-- The table. -/
  table : TableAt p H h b n ks name heap
  /-- The table is not on the stack. -/
  gap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (r 2 - 4240#64, 4240) q
  /-- The node is a block. -/
  live : H.block heap x 200
  /-- It is apart from the table. -/
  nodeGap : ∀ q ∈ (h, 56) :: tableParts h b n ks, Apart (x, 200) q
  /-- It holds the block hash. -/
  key : Spells (x + 8#64) (name x).bytes heap
  /-- It holds the hash code. -/
  code : readLE heap (x + 192#64) 8 = hashCode (name x)
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 80#64
  /-- The table. -/
  u8 : u 8 = h
  /-- The word of the bucket. -/
  u11 : u 11 = b + BitVec.ofNat 64 (8 * bucketOf n (name x))
  /-- The array. -/
  u14 : u 14 = b
  /-- The node. -/
  u18 : u 18 = x
  /-- The guard. -/
  u20 : u 20 = cell
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

end BtcLean.Impl.ISA.RV64.Chain
