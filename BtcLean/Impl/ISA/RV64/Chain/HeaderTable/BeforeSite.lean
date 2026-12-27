import BtcLean.Impl.ISA.BlockImages.CoreIndexRV64
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt

/-!
  # The conditions of the search in a bucket of the header table on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- What the function needs. -/
structure BeforeSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (h b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (k : Hash256) (cell : Word) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code. -/
  code : Linked p CoreIndexRV64.image m
  /-- `memcmp`. -/
  cover : lib.Covers (compareLibrary p)
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176)
  /-- The table. -/
  table : TableAt p H h b n ks name m
  /-- The table is not on the stack. -/
  gap : ∀ q ∈ tableParts h b n ks, Apart (r 2 - 4176#64, 4176) q
  /-- The block hash. -/
  key : Spells (r 12) k.bytes m
  /-- It can be read. -/
  shown : Shown p.readable 1 (r 12, 32)
  /-- It is not on the stack. -/
  keyGap : Apart (r 2 - 4176#64, 4176) (r 12, 32)

end BtcLean.Impl.ISA.RV64.Chain
