import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RemoveNode.Frame
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RemoveNode.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The start of the function that removes an entry from a coin cache on x86-64

Checked claims:

* `removeOpen`: the function has saved the registers of the caller and compares the word of the
  bucket with the word that leads to the node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheShape Entry changes_copy changes_frozen fixed_copy
  frontOf shift_three)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {xs ys : List Entry} {x : Entry} {r : Nat → Word} {m : Memory} {g : Flags}

/-- What the function has at the comparison of the word of the bucket. -/
structure RemoveOpened (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (xs : List Entry) (x : Entry) (ys : List Entry) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  frame : RemoveFrame p lib H fs v x r u m heap
  /-- What has changed. -/
  before : Changes [(r 4 - 120#64, 120)] m heap
  /-- The word of the bucket. -/
  u0 : u 0 = s.array + BitVec.ofNat 64 (8 * s.bucketOf x.key)
  /-- The word that leads to the node. -/
  u2 : u 2 = frontOf v xs
  /-- The next node. -/
  u5 : u 5 = (ys.map Entry.node).headD 0#64
  /-- The table. -/
  u7 : u 7 = v + 368#64
  /-- The word that leads to the node. -/
  u12 : u 12 = frontOf v xs
  /-- The offset of the word of the bucket. -/
  u13 : u 13 = BitVec.ofNat 64 (8 * s.bucketOf x.key)
  /-- The bucket. -/
  u15 : u 15 = BitVec.ofNat 64 (s.bucketOf x.key)

set_option maxRecDepth 65536 in
/-- The function saves its registers. -/
theorem removeOpen (site : RemoveNodeSite p lib H v s xs x ys fs r m) :
    Leads p lib ⟨coreAMD64RemoveNodeBase, r, g, m, fs⟩
      (Reached (coreAMD64RemoveNodeBase + 64#64) fs
        (RemoveOpened p lib H fs v s xs x ys r m)) := by
  have mem := site.mem
  obtain ⟨setting, link, df, stack, top, taken, cache, off, order, blank, short, table, bucket,
    before, node⟩ := site
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have own : Owned (reads p) (writes p) 8 (x.node, 120) := (cache.entries x mem).own
  have array := cache.array
  have index := shift_three (s.bucketOf x.key)
  have keep := setting.host.keep
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .removeNode
  have next := (cache.next order).2
  have objectOff := off _ (.head _)
  have nodeOff := cache.node_off mem off
  have start := fun _ : Unit => setting
  x_run code' 64
  rw [index]
  refine leads_pause (known := fun out => Changes [(r 4 - 120#64, 120)] m out ∧
    readLE out (r 4 - 8#64) 8 = r 15 ∧ readLE out (r 4 - 16#64) 8 = r 14 ∧
    readLE out (r 4 - 24#64) 8 = r 13 ∧ readLE out (r 4 - 32#64) 8 = r 12 ∧
    readLE out (r 4 - 40#64) 8 = r 5 ∧ readLE out (r 4 - 48#64) 8 = r 3 ∧
    readLE out (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8 ∧
    readLE out (v + 392#64) 8 = s.array ∧ readLE out x.node 8 = readLE m x.node 8) ?known ?_
  case known =>
    refine ⟨by region, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
  rintro out ⟨changes, s15, s14, s13, s12, s5, s3, sg, array', link'⟩
  have same : Frozen (user p) m out := changes_frozen (p := user p) changes
    (by simpa using stack.write)
  have back : readLE out (r 4) 8 = readLE m (r 4) 8 := read_copied (changes_copy changes
    (List.forall_mem_singleton.mpr (by region)))
  have sg' : readLE out (r 4 - 64#64) 8 = readLE out (fs + 40#64) 8 :=
    sg.trans (read_copied (fixed_copy (p := user p) same guardFixed)).symm
  refine reached ⟨⟨(start ()).frozen same, by x_fact, by x_fact, by x_fact, by x_fact, back,
    s15, s14, s13, s12, s5, s3, sg'⟩, changes, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
