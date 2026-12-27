import BtcLean.Impl.ISA.BlockImages.CoreIndexAMD64
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.X86.Chain.Objects
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The conditions of the search in a bucket of the header table on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Host
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the function needs. The table at `h` has the array `b` with `n` buckets and the
nodes `ks`. The function looks for the block hash `k`. -/
structure BeforeSite (p : Permissions) (lib : Library) {ok : Word → Prop} (H : Heap ok)
    (h b : Word) (n : Nat) (ks : List Word) (name : Word → Hash256) (k : Hash256) (fs : Word)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib fs
  /-- The code. -/
  code : Linked p CoreIndexAMD64.image m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 24#64, 24)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The table. -/
  table : TableAt (user p) H h b n ks name m
  /-- The table is not on the stack. -/
  gap : ∀ q ∈ tableParts h b n ks, Apart (r 4 - 24#64, 24) q
  /-- The block hash. -/
  key : Spells (r 2) k.bytes m
  /-- It can be read. -/
  shown : Shown (reads p) 1 (r 2, 32)
  /-- It is not on the stack. -/
  keyGap : Apart (r 4 - 24#64, 24) (r 2, 32)

end BtcLean.Impl.ISA.X86.Chain
