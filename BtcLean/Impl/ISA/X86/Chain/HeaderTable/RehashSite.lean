import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The conditions of the function that enlarges the header table on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the function needs. The table at `h` gets `n'` buckets. -/
structure RehashSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (h b : Word)
    (n : Nat) (ks : List Word) (name : Word → Hash256) (n' : Nat) (fs : Word) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib fs
  /-- The code. -/
  code : Linked p CoreIndexAMD64.image m
  /-- The allocator. -/
  heaps : lib.Covers (heapLibrary (native H))
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4168#64, 4168)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. The return address belongs to it. -/
  stackTaken : H.Owned m (r 4 - 4168#64) 4176
  /-- The table. -/
  table : TableAt (user p) H h b n ks name m
  /-- The table is not on the stack. -/
  gap : ∀ q ∈ tableParts h b n ks, Apart (r 4 - 4168#64, 4176) q
  /-- The table is the first argument. -/
  r7 : r 7 = h
  /-- The number of buckets is the second one. -/
  r6 : r 6 = BitVec.ofNat 64 n'
  /-- The new table does not use the word of the object. -/
  many : 2 ≤ n'
  /-- The number of buckets has a bound. -/
  dense : n' ≤ 4 * ks.length + 32
  /-- The allocator can grant the array. -/
  room : ∃ k, H.room m (k + units (8 * n'))

end BtcLean.Impl.ISA.X86.Chain
