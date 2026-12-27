import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Inserted
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Link
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Linked
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.InsertNode.Grow

/-!
# The end of the function that adds an entry to a coin cache on x86-64

Checked claims:

* `insertEnd`: the function counts the new entry and returns the address of its node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheEntryAt CacheShape Entry InsertedAs RowAt Since
  Spread Through changes_copy changes_frozen copy_slice copy_trans fixed_copy linkWork
  part_slice taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The new entry is in the list. The cache had the parts `z` in the memory `mid`. -/
structure InsertTied (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (e : Entry) (r : Nat → Word) (m : Memory) (z : CacheShape) (c : Nat)
    (mid : Memory) (u : Nat → Word) (out : Memory) : Prop where
  /-- The table was ready for the entry. -/
  ready : ∃ w, InsertReady p lib H fs v s e r m z c w mid
  /-- What has changed since then. -/
  changes : Changes ((r 4 - 4352#64, 4296) :: linkWork v z e) mid out
  /-- The list and the buckets. -/
  linked : ∃ es : List Entry, es.Perm (e :: z.entries) ∧
    ∃ slot, RowAt out z.array (v + 408#64) z.count slot (es.map Entry.node) ∧
      ∀ d ∈ es, slot d.node = z.bucketOf d.key
  /-- The number of entries does not include the new one. -/
  size : readLE out (v + 416#64) 8 = BitVec.ofNat 64 z.entries.length
  /-- The frame. -/
  frame : InsertFrame p lib H fs v e r u m out

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word}
  {s z : CacheShape} {e : Entry} {r u : Nat → Word} {m mid out fin : Memory} {c : Nat}
  {g : Flags}

/-- The cache after the function has counted the entry. -/
private theorem InsertTied.inserted (site : InsertNodeSite p lib H v s e fs r m)
    (now : InsertTied p lib H fs v s e r m z c mid u out)
    (store : Changes [(v + 416#64, 8)] out fin)
    (size : readLE fin (v + 416#64) 8 = BitVec.ofNat 64 (z.entries.length + 1)) :
    ∃ z', InsertedAs (user p) H v s e (r 4) m z' c fin := by
  obtain ⟨⟨w, ready⟩, changes, ⟨es, order, slot, row, place⟩, -, -⟩ := now
  have cache := ready.cache
  have same := ready.same
  have extra : z.extra = [e.range] := same.2.2.2.2.trans site.extra
  have lone : e.range ∈ z.extra := extra ▸ .head _
  have under : Part (r 4 - 4352#64, 4352) (r 4 - 4360#64, 4368) := by region
  have stack : H.Owned mid (r 4 - 4352#64) 4352 :=
    ready.step.owned (taken_part site.stackTaken under) fun f mem =>
      (site.off f mem).symm.mono_right under
  have off : ∀ f ∈ z.ranges v, Apart (r 4 - 4352#64, 4352) f := fun f mem =>
    (ready.spread.apart site.stackTaken (fun g inside => (site.off g inside).symm) f
      mem).symm.mono under
  have all : Changes ((r 4 - 4352#64, 4352) :: linkWork v z e) mid fin :=
    (changes.parts (List.forall_mem_cons.mpr ⟨⟨_, .head _, .head (by omega)⟩,
      fun q mem => ⟨q, .tail _ mem, .refl⟩⟩)).trans
      (store.parts (List.forall_mem_singleton.mpr ⟨_, .tail _ (.head _), by region⟩))
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have cell (d : Entry) (mem : d ∈ es) : Apart (v, 456) d.range := by
    rcases List.mem_cons.mp (order.mem_iff.mp mem) with rfl | mem
    · exact cache.cell_off (CacheShape.cell_mem (CacheShape.lone_cell
        (List.mem_append_right _ lone)))
    · exact cache.cell_off (CacheShape.range_mem mem)
  have part : Part (v + 416#64, 8) (v, 456) := by region
  have row := row.copied (changes_copy store (by simpa using by region)) (fun y mem => by
      obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      exact changes_copy store (List.forall_mem_singleton.mpr
        (((cell d at_).mono part).mono_right (.head (by omega)))))
    (changes_copy store (List.forall_mem_singleton.mpr
      (cache.words_off.mono (part_slice (o := 416) (by omega))))) fun y mem => by
      obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      rw [place d at_]
      exact CacheShape.bucket_lt cache.some _
  have since := Since.changes (H := H) all
    (List.forall_mem_cons.mpr ⟨stack, cache.link_taken ready.entry.taken⟩)
  have wide : Through H H.room (z.ranges v) [(r 4 - 4352#64, 4352)] 0 mid fin :=
    since.plain.view (F := []) (by simp) (List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_append_right _ (.head _), .refl⟩, fun q mem => by
        obtain ⟨f, inside, part⟩ := cache.link_inside lone q mem
        exact ⟨f, List.mem_append_left _ inside, part⟩⟩)
  have low : Part (v, 56) (v, 456) := .head (by omega)
  have ranges := CacheShape.linked_ranges (v := v) order site.blank
  refine ⟨z.linked es,
    { cache := cache.linked ready.entry extra site.blank site.plain
        (fun d mem => site.new d (ready.order.mem_iff.mp mem))
        (ready.order.length_eq ▸ site.less) stack off all order ⟨slot, row, place⟩ size
      order := order.trans (.cons _ ready.order)
      same := ⟨same.1, same.2.1, same.2.2.1, same.2.2.2.1⟩
      extra := rfl
      step := ready.step.join wide ready.spread (List.forall_mem_singleton.mpr
        (.inl ⟨_, List.mem_append_right _ (.head _), .refl⟩))
      cost := ready.cost
      spread := fun x own gap => outside_iff.mpr fun f mem =>
        outside_iff.mp (ready.spread x own gap) f (ranges.mem_iff.mp mem)
      low := copy_trans (since.copy (taken_part cache.taken low) ?_) ready.low }⟩
  refine List.forall_mem_cons.mpr ⟨(off _ (.head _)).mono_right low, fun q mem => ?_⟩
  exact cache.kept_object (cache.link_range lone q mem) (.inl .refl)

set_option maxRecDepth 65536 in
/-- The function counts the entry and returns. -/
theorem insertEnd (site : InsertNodeSite p lib H v s e fs r m)
    (now : InsertTied p lib H fs v s e r m z c mid u out) :
    Leads p lib ⟨coreAMD64InsertNodeBase + 108#64, u, g, out, fs⟩
      (Handed H ⟨coreAMD64InsertNodeBase, r, f, m, fs⟩
        (s.ranges v ++ [(r 4 - 4352#64, 4352)]) fun q fin => q 0 = e.node ∧
          ∃ z c, InsertedAs (user p) H v s e (r 4) m z c fin) := by
  have finish := fun fin => now.inserted (fin := fin) site
  have link := site.link
  have top := site.top
  have cache := site.cache
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have stack := site.stack
  have objectOff := site.off _ (.head _)
  obtain ⟨-, -, -, size, frame⟩ := now
  obtain ⟨setting, u3, u4, u12, u15, df, back, s14, s13, s12, s5, s3, sg⟩ := frame
  have keep := setting.host.keep
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .insertNode
  have start := fun _ : Unit => setting
  have more : BitVec.ofNat 64 z.entries.length + 1#64 =
      BitVec.ofNat 64 (z.entries.length + 1) := (BitVec.ofNat_add ..).symm
  x_run code' 113
  rw [more]
  refine leads_pause (known := fun fin => Changes [(v + 416#64, 8)] out fin ∧
    readLE fin (v + 416#64) 8 = BitVec.ofNat 64 (z.entries.length + 1))
    ⟨by region, by x_fact⟩ ?_
  rintro fin ⟨changes, number⟩
  obtain ⟨z', result⟩ := finish fin changes number
  have still : Frozen (user p) out fin := changes_frozen (p := user p) changes
    (by simpa using by region)
  have code' := ((start ()).frozen still).code .insertNode
  have words := changes_copy changes (show ∀ q ∈ [(v + 416#64, 8)],
      Apart q (r 4 - 48#64, 56) from List.forall_mem_singleton.mpr
    ((objectOff.symm.mono_right (show Part (r 4 - 48#64, 56) (r 4 - 4360#64, 4368) by
      region)).mono (show Part (v + 416#64, 8) (v, 456) by region)))
  have slot (k : Nat) (a : Word) (eq : r 4 - 48#64 + BitVec.ofNat 64 k = a) (fit : k + 8 ≤ 56) :
      readLE fin a 8 = readLE out a 8 :=
    eq ▸ read_copied (copy_slice words (o := k) (k := 8) fit)
  have back' := (slot 48 (r 4) (by bv_omega) (by omega)).trans back
  have s14' := (slot 40 (r 4 - 8#64) (by bv_omega) (by omega)).trans s14
  have s13' := (slot 32 (r 4 - 16#64) (by bv_omega) (by omega)).trans s13
  have s12' := (slot 24 (r 4 - 24#64) (by bv_omega) (by omega)).trans s12
  have s5' := (slot 16 (r 4 - 32#64) (by bv_omega) (by omega)).trans s5
  have s3' := (slot 8 (r 4 - 40#64) (by bv_omega) (by omega)).trans s3
  have sg' := ((slot 0 (r 4 - 48#64) (by simp) (by omega)).trans sg).trans
    (read_copied (fixed_copy (p := user p) still guardFixed)).symm
  clear back s14 s13 s12 s5 s3 sg changes finish words slot
  x_run code'
  x_run code'
  exact handed_back rfl (by x_fact) (by x_keeps) (by x_fact) result.step.keeps
    ⟨by x_fact, z', c, result⟩

end BtcLean.Impl.ISA.X86.Chain
