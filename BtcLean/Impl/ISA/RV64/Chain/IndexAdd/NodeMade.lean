import BtcLean.Block.BlockHash
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Fields
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.Frame
import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # The new node of the header table before its insertion on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The new node at `z` holds the header `x`. The entry has no predecessor yet. The memory
was `m` at the start. -/
structure NodeMade (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell z : Word)
    (x : BlockHeader) (r : Nat → Word) (m heap : Memory) : Prop where
  /-- The frame. -/
  frame : IndexFrame p lib cell r heap
  /-- Read-only bytes are the same. -/
  same : Frozen p m heap
  /-- The step so far. -/
  since : Since H [] [(r 2 - 5088#64, 5088)] 1 m heap
  /-- The program may use the node. -/
  own : Owned p.readable p.writable 16 (z, 200)
  /-- The node is a block. -/
  live : H.block heap z 200
  /-- The block is new. -/
  fresh : Unused H m (z, 200)
  /-- The block hash. -/
  hash : Spells (z + 8#64) x.hash.bytes heap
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
