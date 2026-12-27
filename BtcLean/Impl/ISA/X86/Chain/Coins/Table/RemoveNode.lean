import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheErase
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RemoveNode.Buckets
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RemoveNode.Unlink

/-!
# The removal of an entry from the coin cache on x86-64

`_M_erase` of the map of the coins receives the bucket of an entry, the word that leads to the node
and the node. It takes the node out of the list of the table and out of the ring of the changed
entries, gives its memory back to the pool and returns the next node. The caller has already
moved the coin of the entry elsewhere or cleared it.

Checked claims:

* `leads_removeNode`: the cache is complete without the entry, and the function returns the next
  node.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry Since changes_copy changes_frozen
  cutWork headOf head_part part_slice table_slice)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {xs ys : List Entry} {x : Entry} {r u : Nat → Word} {m heap out : Memory} {f g : Flags}

/-- What the last part of the function writes. -/
private abbrev lastWrites (v : Word) (s : CacheShape) (x : Entry) : List (Word × Nat) :=
  [(x.node, 8), headOf s.pool 15, (v + 416#64, 8)]

/-- The nodes are apart from the object of the pool. -/
private theorem pool_apart (cache : CacheAt (user p) H v s m) (mem : x ∈ s.entries) :
    Apart x.range (s.pool, 200) :=
  (cache.pooled.idle (.head _)).2.1 _ (CacheShape.entry_cell mem)

/-- The cache after the last writes. -/
private theorem erased_after (site : RemoveNodeSite p lib H v s xs x ys fs r m)
    (now : RemoveUnlinked p lib H fs v s xs x ys r m u heap)
    (changes : Changes (lastWrites v s x) heap out)
    (size : readLE out (v + 416#64) 8 = BitVec.ofNat 64 (xs ++ ys).length)
    (link : readLE out x.node 8 = readLE m (headOf s.pool 15).1 8)
    (head : readLE out (headOf s.pool 15).1 8 = x.node) :
    CacheAt (user p) H v (s.erased x (xs ++ ys)) out ∧
      Since H [] ((r 4 - 120#64, 120) :: cutWork v s) 0 m out := by
  have cache := site.cache
  have low : Part (r 4 - 120#64, 120) (r 4 - 120#64, 128) := .head (by omega)
  have taken : H.Owned m (r 4 - 120#64) 120 := RV64.Chain.taken_part site.stackTaken low
  have off : ∀ f ∈ s.ranges v, Apart (r 4 - 120#64, 120) f := fun f mem =>
    (site.off f mem).mono low
  obtain ⟨-, ⟨S, before, -, parts⟩, ⟨slot, row, place⟩, ring, -⟩ := now
  have sub : ∀ d ∈ xs ++ ys, d ∈ s.entries := fun d mem => by
    rw [site.order]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  have once := cache.nodes_once
  rw [site.nodes, List.nodup_middle, List.nodup_cons, ← List.map_append] at once
  have differ : ∀ d ∈ xs ++ ys, x.node ≠ d.node := fun d mem eq =>
    once.1 (eq ▸ List.mem_map_of_mem mem)
  have headIn : Part (headOf s.pool 15) (s.pool, 200) := head_part (by omega)
  have far := cache.pool_off _ (.head _)
  have object := cache.node_object site.mem
  have pool := pool_apart cache site.mem
  have away (c : Word × Nat) (one : Apart (x.node, 8) c) (two : Apart (s.pool, 200) c)
      (three : Apart (v + 416#64, 8) c) : Copy heap out c.1 c.1 c.2 := by
    refine changes_copy changes ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨one, two.mono headIn, three⟩
  have node (d : Entry) (mem : d ∈ xs ++ ys) : Copy heap out d.node d.node 8 :=
    away (d.node, 8)
      (((cache.entries_apart site.mem (sub d mem) (differ d mem)).mono
        (.head (by omega))).mono_right (.head (by omega)))
      ((pool_apart cache (sub d mem)).symm.mono_right (.head (by omega)))
      (((cache.node_object (sub d mem)).mono (part_slice (o := 416) (by omega))).mono_right
        (.head (by omega)))
  have inside : ∀ w ∈ lastWrites v s x, ∃ q ∈ (r 4 - 120#64, 120) :: cutWork v s, Part w q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨(x.node, 8), ?_, .refl⟩, ⟨headOf s.pool 15, ?_, .refl⟩, ⟨(v + 408#64, 16), ?_, ?_⟩⟩
    · simp only [cutWork, List.mem_cons, List.mem_append, List.mem_map]
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x, site.mem, rfl⟩)))))
    · simp [cutWork]
    · simp [cutWork]
    · region
  have all : Changes ((r 4 - 120#64, 120) :: cutWork v s) m out :=
    ((before.mono (List.subset_append_left _ _)).trans
      (changes.mono (List.subset_append_right _ _))).parts
        (List.forall_mem_append.mpr ⟨parts, inside⟩)
  refine ⟨cache.erased site.order site.blank taken off all
    ⟨slot, row.copied (away (v + 408#64, 8) ?_ ?_ ?_) (fun y mem => ?_)
      (away (s.array, 8 * s.count) ?_ ?_ ?_) (fun y mem => ?_), place⟩ ?_ size link head,
    Since.changes all (List.forall_mem_cons.mpr ⟨taken, cache.cut_taken⟩)⟩
  · exact (object.symm.mono (.head (by omega))).mono_right (part_slice (o := 408) (by omega))
  · exact far.symm.mono_right (table_slice (o := 408) (by omega))
  · region
  · obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
    exact node d at_
  · exact (cache.array_cell (List.mem_append_left _
      (List.mem_map_of_mem site.mem))).symm.mono (.head (by omega))
  · exact (cache.loose_pool (.inr (.inr (.inl rfl)))).symm
  · exact (cache.loose_size (.inr (.inr (.inl rfl)))).symm
  · obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
    exact place d at_ ▸ CacheShape.bucket_lt cache.some _
  · have member (z : Word) (mem : z ∈ (v + 256#64) :: s.ring) (c : Word × Nat)
        (part : Part c (z + 40#64, 16)) : Copy heap out c.1 c.1 c.2 := by
      have loose : RV64.Chain.LooseRange v s (z + 40#64, 16) := .inr (.inr (.inr ⟨z, mem, .refl⟩))
      exact away c (((cache.member_link mem (.tail _ (List.mem_map_of_mem site.mem))).mono
        part).symm) ((cache.loose_pool loose).mono part).symm
        ((cache.loose_size loose).mono part).symm
    refine ring.same
      (fun z mem => read_copied (member z ?_ (z + 48#64, 8) (by region)))
      fun z mem => read_copied (member z ?_ (z + 40#64, 8) (.head (by omega)))
    · exact (List.mem_cons.mp mem).elim (· ▸ .head _) fun mem =>
        .tail _ (List.mem_of_mem_erase mem)
    · exact (List.mem_append.mp mem).elim (fun mem => .tail _ (List.mem_of_mem_erase mem))
        fun mem => List.mem_singleton.mp mem ▸ .head _

set_option maxRecDepth 65536 in
/-- The function gives the node back, counts the entries and returns. -/
private theorem removeEnd (site : RemoveNodeSite p lib H v s xs x ys fs r m)
    (now : RemoveUnlinked p lib H fs v s xs x ys r m u heap) :
    Leads p lib ⟨coreAMD64RemoveNodeBase + 152#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64RemoveNodeBase, r, f, m, fs⟩ ((r 4 - 120#64, 120) :: cutWork v s)
        fun q out => q 0 = (ys.map Entry.node).headD 0#64 ∧
          CacheAt (user p) H v (s.erased x (xs ++ ys)) out ∧
          Since H [] ((r 4 - 120#64, 120) :: cutWork v s) 0 m out) := by
  have cache := site.cache
  have link := site.link
  have short := site.short
  have stack := site.stack
  have top := site.top
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have objectOff := site.off _ (.head _)
  have own : Owned (reads p) (writes p) 8 (x.node, 120) := (cache.entries x site.mem).own
  have poolOwn : Owned (reads p) (writes p) 8 (s.pool, 200) := cache.pooled.object
  have nodeOff := cache.node_off site.mem site.off
  have poolOff := cache.off_pool site.off _ (.head _)
  have apart := cache.node_object site.mem
  have far := cache.pool_off _ (.head _)
  have away := pool_apart cache site.mem
  have finish := fun out => erased_after (out := out) site now
  obtain ⟨frame, ⟨S, before, loose, -⟩, -, -, u5⟩ := now
  have setting := frame.setting
  have u3 := frame.u3
  have u4 := frame.u4
  have u14 := frame.u14
  have df := frame.df
  have back := frame.back
  have s15 := frame.s15
  have s14 := frame.s14
  have s13 := frame.s13
  have s12 := frame.s12
  have s5 := frame.s5
  have s3 := frame.s3
  have sg := frame.sg
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .removeNode
  have script : readLE heap (x.node + 108#64) 4 = readLE m (x.node + 108#64) 4 :=
    read_copied (changes_copy before fun q mem => cache.loose_node (loose q mem) site.mem
      (by region))
  have pool : readLE heap (v + 384#64) 8 = s.pool :=
    (read_copied (changes_copy before fun q mem => cache.loose_object (loose q mem)
      (by region))).trans cache.pool
  have size : readLE heap (v + 416#64) 8 = BitVec.ofNat 64 s.entries.length :=
    (read_copied (changes_copy before fun q mem => cache.loose_size (loose q mem))).trans cache.size
  have first : readLE heap (s.pool + 152#64) 8 = readLE m (s.pool + 152#64) 8 :=
    read_copied (changes_copy before fun q mem => (cache.loose_pool (loose q mem)).mono_right
      (by region))
  have fewer : BitVec.ofNat 64 s.entries.length + 18446744073709551615#64 =
      BitVec.ofNat 64 (xs ++ ys).length := by
    have more : s.entries.length = (xs ++ ys).length + 1 := by
      rw [site.order, List.length_append, List.length_append, List.length_cons]
      exact (Nat.add_assoc ..).symm
    have back (a : Word) : a + 1#64 + 18446744073709551615#64 = a := by
      rw [BitVec.add_assoc]
      exact BitVec.add_zero a
    rw [more, BitVec.ofNat_add]
    exact back _
  have direct : ¬28 < ((readLE m (x.node + 108#64) 4).setWidth 32).toNat := by
    rw [BitVec.toNat_setWidth]
    have := Nat.mod_le (readLE m (x.node + 108#64) 4).toNat (2 ^ 32)
    omega
  x_run code' 158
  rw [ite_eq_right direct]
  x_run code' 184
  rw [fewer]
  refine leads_pause (known := fun fin => Changes (lastWrites v s x) heap fin ∧
    readLE fin (v + 416#64) 8 = BitVec.ofNat 64 (xs ++ ys).length ∧
    readLE fin x.node 8 = readLE m (headOf s.pool 15).1 8 ∧
    readLE fin (headOf s.pool 15).1 8 = x.node) ?known ?_
  case known =>
    change Changes [(x.node, 8), (s.pool + 152#64, 8), (v + 416#64, 8)] _ _ ∧ _ ∧
      _ = readLE m (s.pool + 152#64) 8 ∧ readLE _ (s.pool + 152#64) 8 = _
    exact ⟨by region, by x_fact, by x_fact, by x_fact⟩
  rintro fin ⟨changes, size, link', head⟩
  obtain ⟨full, step⟩ := finish fin changes size link' head
  have still : Frozen (user p) heap fin := changes_frozen (p := user p) changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region⟩)
  have kept {o : Word} (part : Part (o, 8) (r 4 - 64#64, 72)) :
      readLE fin o 8 = readLE heap o 8 := by
    have whole : Part (o, 8) (r 4 - 120#64, 128) := part.trans (by region)
    refine read_copied (changes_copy changes ?_)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨((nodeOff.mono whole).mono_right (.head (by omega))).symm,
      ((poolOff.mono whole).mono_right (head_part (by omega))).symm,
      ((objectOff.mono whole).mono_right (part_slice (o := 416) (by omega))).symm⟩
  replace back := (kept (o := r 4) (by region)).trans back
  replace s15 := (kept (o := r 4 - 8#64) (by region)).trans s15
  replace s14 := (kept (o := r 4 - 16#64) (by region)).trans s14
  replace s13 := (kept (o := r 4 - 24#64) (by region)).trans s13
  replace s12 := (kept (o := r 4 - 32#64) (by region)).trans s12
  replace s5 := (kept (o := r 4 - 40#64) (by region)).trans s5
  replace s3 := (kept (o := r 4 - 48#64) (by region)).trans s3
  replace sg := ((kept (o := r 4 - 64#64) (by region)).trans sg).trans
    (Frozen.read still guardFixed).symm
  clear code' changes finish kept
  have code' := (frame.setting.frozen still).code .removeNode
  x_run code'
  x_run code'
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_fact) step.keeps
    ⟨by x_fact, full, step⟩

/-- `_M_erase` for the entry `x` of the cache at `v`. -/
theorem leads_removeNode (site : RemoveNodeSite p lib H v s xs x ys fs r m) :
    Leads p lib ⟨coreAMD64RemoveNodeBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64RemoveNodeBase, r, f, m, fs⟩ ((r 4 - 120#64, 120) :: cutWork v s)
        fun q out => q 0 = (ys.map Entry.node).headD 0#64 ∧
          CacheAt (user p) H v (s.erased x (xs ++ ys)) out ∧
          Since H [] ((r 4 - 120#64, 120) :: cutWork v s) 0 m out) := by
  refine (removeCut (g := f) site).bind fun t hold => ?_
  obtain ⟨at_, tls, cut⟩ := hold
  obtain ⟨_, u, g, heap, seg⟩ := t
  subst at_
  subst tls
  refine (removeUnlink site cut).bind fun t hold => ?_
  obtain ⟨at_, tls, free⟩ := hold
  obtain ⟨_, w, g', out, seg'⟩ := t
  subst at_
  subst tls
  exact removeEnd site free

end BtcLean.Impl.ISA.X86.Chain
