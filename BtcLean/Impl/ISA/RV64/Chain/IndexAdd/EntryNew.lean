import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.EntryRun
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Fields

/-!
  # The state of `AddToBlockIndex` right after the insertion on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open CoreSpend (Data)

/-- The cost of the first two requests. -/
abbrev insertCost (ks : List Word) : Nat := 1 + units (8 * (4 * ks.length + 32))

/-- The new node is linked. The other fields of its entry are still empty. -/
structure EntryNew (p : Permissions) (lib : Library) (H : Heap (Data p)) (M b : Word) (n : Nat)
    (ks : List Word) (name : Word → Hash256) (t : Shape) (x : BlockHeader) (cell : Word)
    (r : Nat → Word) (m : Memory) (z c : Word) (n' : Nat) (ks' : List Word)
    (gone : List (Word × Nat)) (heap : Memory) : Prop extends
    EntryRun p lib H M b n ks name t x cell r m z c n' ks' gone (insertCost ks) heap where
  /-- The fields of the header. -/
  fields : EntryFields z x heap
  /-- There is no previous entry. -/
  previous : readLE heap (z + 48#64) 8 = 0#64
  /-- There is no entry further back. -/
  skip : readLE heap (z + 56#64) 8 = 0#64
  /-- The height is zero. -/
  height : readLE heap (z + 64#64) 4 = 0#64
  /-- The status is zero. -/
  status : readLE heap (z + 128#64) 4 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
