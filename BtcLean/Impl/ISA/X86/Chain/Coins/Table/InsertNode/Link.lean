import BtcLean.Impl.ISA.X86.Chain.Coins.Table.InsertNode.Tied

/-!
# A new node in the list of a coin cache on x86-64

Checked claims:

* `InsertReady.tied`: the frame and the number of entries survive the writes for the new node.
* `insertUsed`: the node becomes the first one of its bucket.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry RowAt bucketWord changes_copy
  changes_frozen copy_slice link_cell link_work linkCells linkWork part_slice perm_nodes
  shift_three)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs a : Word}
  {s z : CacheShape} {e : Entry} {r u w : Nat → Word} {m heap out : Memory} {c : Nat}
  {name : Word → OutPoint} {g : Flags}

/-- The new entry is in the list. -/
theorem InsertReady.tied (site : InsertNodeSite p lib H v s e fs r m)
    (now : InsertReady p lib H fs v s e r m z c u heap)
    (changes : Changes ((r 4 - 4352#64, 4296) :: linkCells v z e) heap out)
    (named : name e.node = e.key ∧ ∀ d ∈ z.entries, name d.node = d.key)
    {ks : List Word} (order : ks.Perm (e.node :: z.nodes))
    (row : RowAt out z.array (v + 408#64) z.count (fun y => z.bucketOf (name y)) ks)
    (still : Frozen (user p) heap out) (kept : RV64.Wide.Keeps [3, 4, 12, 15] w u)
    (df : Forward w) : InsertTied p lib H fs v s e r m z c heap w out := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  have stack := site.stack
  have gap : Apart (r 4 - 4352#64, 4296) (r 4 - 48#64, 56) := by region
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have part : Part (v + 416#64, 8) (v, 456) := by region
  have under : Part (r 4 - 4352#64, 4352) (r 4 - 4360#64, 4368) := by region
  have far : ∀ f ∈ z.ranges v, Apart (r 4 - 4360#64, 4368) f := fun f mem =>
    (now.spread.apart site.stackTaken (fun g inside => (site.off g inside).symm) f mem).symm
  have off : ∀ f ∈ z.ranges v, Apart (r 4 - 4352#64, 4352) f := fun f mem =>
    (far f mem).mono under
  obtain ⟨es, order', rfl⟩ := perm_nodes (es := e :: z.entries) order
  refine
    { ready := ⟨u, now⟩
      changes := changes.parts (List.forall_mem_cons.mpr
        ⟨⟨_, .head _, .refl⟩, fun q mem => by
          obtain ⟨w, inside, part⟩ := link_work mem
          exact ⟨w, .tail _ inside, part⟩⟩)
      linked := ⟨es, order', _, row, fun d mem => ?_⟩
      size := (read_copied (changes_copy changes (List.forall_mem_cons.mpr
        ⟨((off _ (.head _)).mono (.head (by omega))).mono_right part,
          cache.cells_size lone⟩))).trans cache.size
      frame := now.frame.copied still (changes_copy changes (List.forall_mem_cons.mpr
        ⟨gap, fun q mem => ?_⟩)) kept df }
  · rcases List.mem_cons.mp (order'.mem_iff.mp mem) with rfl | mem
    · exact congrArg _ named.1
    · exact congrArg _ (named.2 d mem)
  · obtain ⟨w, inside, one⟩ := link_work mem
    obtain ⟨f, inside, two⟩ := cache.link_inside lone w inside
    exact ((far f inside).symm.mono (one.trans two)).mono_right (by region)

set_option maxRecDepth 65536 in
/-- The bucket has other entries. -/
theorem insertUsed (site : InsertNodeSite p lib H v s e fs r m)
    (now : InsertReady p lib H fs v s e r m z c u heap)
    (used : bucketWord heap z.array (z.bucketOf e.key) ≠ 0#64) :
    Leads p lib ⟨coreAMD64InsertNodeBase + 74#64, u, g, heap, fs⟩
      (Reached (coreAMD64InsertNodeBase + 108#64) fs
        (InsertTied p lib H fs v s e r m z c heap)) := by
  have cache := now.cache
  have extra : z.extra = [e.range] := now.same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  obtain ⟨name, mine, others, row⟩ := cache.new_row lone
  have zone := cache.link_zone now.entry.own lone fun zero => site.setting.host.null zero.2
  have lt := CacheShape.bucket_lt cache.some e.key
  generalize ha : bucketWord heap z.array (z.bucketOf e.key) = a at used
  have word' : bucketWord heap z.array (z.bucketOf (name e.node)) = a := by rw [mine, ha]
  have old := ha ▸ row.word_mem (ha ▸ used) lt
  have at_ : a ∈ (v + 408#64) :: e.node :: z.nodes := by
    simp only [List.mem_cons] at old ⊢
    tauto
  have other : a ≠ e.node := fun eq => by
    have once := zone.once
    rw [List.nodup_cons, List.nodup_cons] at once
    rcases List.mem_cons.mp old with same | mem
    · exact once.1 (by simp [← same, eq])
    · exact once.2.1 (eq ▸ mem)
  have offAX := zone.two at_ (.tail _ (.head _)) other
  have place : Owned (reads p) (writes p) 8
      (z.array + BitVec.ofNat 64 (8 * z.bucketOf e.key), 8) := zone.place lt
  have ownA : Owned (reads p) (writes p) 8 (a, 8) := zone.own a at_
  have ownX : Owned (reads p) (writes p) 8 (e.node, 8) := zone.own e.node (by simp)
  have offX := zone.away (y := e.node) (by simp) lt
  have offA := zone.away at_ lt
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have array := cache.array
  have joined := fun out => row.joined (heap := out) zone
    (fun y => CacheShape.bucket_lt cache.some (name y)) word' used
  have finish := fun out w => now.tied (out := out) (w := w) (name := name) site
  have u3 := now.frame.u3
  have u12 := now.frame.u12
  have df := now.frame.df
  have u5 := now.u5
  have code' := now.frame.setting.code .insertNode
  replace now := fun _ : Unit => now
  simp only [bucketWord] at ha
  have word : readLE heap (z.array + BitVec.ofNat 64 (8 * z.bucketOf e.key)) 8 = a := ha
  have index := shift_three (z.bucketOf e.key)
  x_run code' 82
  rw [index]
  x_run code' 95
  refine leads_branch (fun no => absurd no used) fun _ => ?_
  x_run code' 108
  refine leads_pause (known := fun out => Changes [(e.node, 8), (a, 8)] heap out ∧
    readLE out e.node 8 = readLE heap a 8 ∧ readLE out a 8 = e.node)
    ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro out ⟨changes, link, first⟩
  obtain ⟨ks, order, row, -⟩ := joined out changes link first
  have still : Frozen (user p) heap out := changes_frozen (p := user p) changes
    (by simpa using ⟨ownX.write, ownA.write⟩)
  refine reached (finish out _ (changes.parts ?_) ⟨mine, others⟩ order row still
    (by x_keeps) (by x_fact))
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨_, .tail _ (link_cell (by simp)), .refl⟩, ⟨_, .tail _ (link_cell at_), .refl⟩⟩

end BtcLean.Impl.ISA.X86.Chain
