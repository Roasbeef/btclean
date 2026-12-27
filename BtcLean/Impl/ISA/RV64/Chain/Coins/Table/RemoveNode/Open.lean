import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RemoveNode.Site

/-!
# The start of the function that removes an entry from a coin cache on RV64

Checked claims:

* `removeOpen`: the function has the address of the next node and the word of the bucket.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The function has saved its registers. -/
structure RemoveOpened (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (xs : List Entry) (x : Entry) (ys : List Entry) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  held : FrameHeld p lib H cell 96 88 removeSaves removeSame r u heap
  /-- What has changed. -/
  before : Changes [(r 2 - 192#64, 192)] m heap
  /-- The node. -/
  u8 : u 8 = x.node
  /-- The next node. -/
  u9 : u 9 = (ys.map Entry.node).headD 0#64
  /-- The table. -/
  u10 : u 10 = v + 368#64
  /-- The word that leads to the node. -/
  u12 : u 12 = frontOf v xs
  /-- The word of the bucket. -/
  u14 : u 14 = bucketWord m s.array (s.bucketOf x.key)
  /-- Its address. -/
  u15 : u 15 = s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key)
  /-- The word that leads to the node. -/
  u18 : u 18 = frontOf v xs
  /-- The bucket. -/
  u19 : u 19 = BitVec.ofNat 64 (s.bucketOf x.key)
  /-- The offset of its word. -/
  u20 : u 20 = BitVec.ofNat 64 (8 * s.bucketOf x.key)
  /-- The table. -/
  u21 : u 21 = v + 368#64
  /-- The guard. -/
  u22 : u 22 = cell

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {xs ys : List Entry} {x : Entry} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The function saves its registers. -/
theorem removeOpen (site : RemoveNodeSite p lib H v s xs x ys cell r m) :
    Leads p lib ⟨coreRV64RemoveNodeBase, r, m⟩
      (Reached (coreRV64RemoveNodeBase + 56#64)
        (RemoveOpened p lib H cell v s xs x ys r m)) := by
  have mem := site.mem
  have next := (site.cache.next site.order).2
  obtain ⟨setting, link, stack, taken, cache, off, order, blank, short, table, bucket, before,
    node⟩ := site
  have object := cache.object
  have own := (cache.entries x mem).own
  have array := cache.array
  have index := shift_three (s.bucketOf x.key)
  have place := shown_word cache.owned.toShown (CacheShape.bucket_lt cache.some x.key)
  have objectOff := off _ (.head _)
  have nodeOff := cache.node_off mem off
  have offB := (cache.array_off off).mono_right
    (part_slice (a := s.array) (n := 8 * s.count) (o := 8 * s.bucketOf x.key) (k := 8) (by
      have := CacheShape.bucket_lt cache.some x.key
      omega))
  have start := fun _ : Unit => setting
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, -⟩ := id setting.host
  have code' := setting.code .removeNode
  rv_run code' 10
  rw [index]
  rv_run code' 56
  refine leads_pause (known := fun out => Changes [(r 2 - 192#64, 192)] m out ∧
    SavedAt r out removeSaves ∧ readLE out (r 2 - 88#64) 8 = readLE out cell 8) ?_ ?_
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> rv_fact
  rintro heap ⟨all, saved, sg⟩
  have same : Frozen p m heap := changes_frozen all (by simpa using stack.write)
  refine reached ⟨⟨(start ()).frozen same, ?_, ?_, saved, sg⟩, all, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
