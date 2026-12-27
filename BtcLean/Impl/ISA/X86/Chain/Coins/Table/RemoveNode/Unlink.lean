import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RemoveNode.Unlink
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RemoveNode.Cut

/-!
# The ring without the removed entry on x86-64

An entry with a flag is a member of the ring of the changed entries. The function joins its two
neighbours.

Checked claims:

* `removeUnlink`: the entry is in no list any more.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Entry Links LooseRange RowAt changes_copy
  changes_frozen copy_head copy_slice cutWork frontOf last_near lastLink nextLink part_slice)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The entry `x` is neither in the hash table nor in the ring. -/
structure RemoveUnlinked (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (xs : List Entry) (x : Entry) (ys : List Entry) (r : Nat → Word)
    (m : Memory) (u : Nat → Word) (out : Memory) : Prop where
  /-- The frame. -/
  frame : RemoveFrame p lib H fs v x r u m out
  /-- What has changed. -/
  changes : ∃ S, Changes S m out ∧ (∀ q ∈ S, LooseRange v s q) ∧
    ∀ q ∈ S, ∃ w ∈ (r 4 - 120#64, 120) :: cutWork v s, Part q w
  /-- The list and the buckets. -/
  row : ∃ slot, RowAt out s.array (v + 408#64) s.count slot ((xs ++ ys).map Entry.node) ∧
    ∀ d ∈ xs ++ ys, slot d.node = s.bucketOf d.key
  /-- The ring. -/
  ring : Links out (v + 256#64) (s.ring.erase (x.node + 8#64)) (v + 256#64)
  /-- The next node. -/
  u5 : u 5 = (ys.map Entry.node).headD 0#64

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {xs ys : List Entry} {x : Entry} {r u w : Nat → Word} {m heap out : Memory} {g : Flags}

/-- The pointers that change for an entry that is no member of the ring. -/
private theorem loose_first (site : RemoveNodeSite p lib H v s xs x ys fs r m) :
    ∀ q ∈ [(r 4 - 120#64, 120), (frontOf v xs, 8), (s.array, 8 * s.count)],
      LooseRange v s q ∧ ∃ w ∈ (r 4 - 120#64, 120) :: cutWork v s, Part q w := by
  have front : ∃ y ∈ (v + 408#64) :: s.nodes, (frontOf v xs, 8) = (y, 8) := by
    refine ⟨frontOf v xs, ?_, rfl⟩
    have := last_near (v + 408#64) (xs.map Entry.node)
    rw [site.nodes]
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have more (q : Word × Nat) (all : ∃ w ∈ cutWork v s, Part q w) :
      ∃ w ∈ (r 4 - 120#64, 120) :: cutWork v s, Part q w :=
    all.imp fun _ ⟨mem, part⟩ => ⟨.tail _ mem, part⟩
  have low : Part (r 4 - 120#64, 120) (r 4 - 120#64, 128) := .head (by omega)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨.inl fun f mem => (site.off f mem).mono low, _, .head _, .refl⟩,
    ⟨.inr (.inl front), more _ (site.cache.loose_cut (.inl front))⟩,
    ⟨.inr (.inr (.inl rfl)), more _ (site.cache.loose_cut (.inr (.inl rfl)))⟩⟩

/-- The ring before the function changes it. -/
private theorem ring_before (site : RemoveNodeSite p lib H v s xs x ys fs r m)
    (now : RemoveCut p lib H fs v s xs x ys r m u heap) :
    Links heap (v + 256#64) s.ring (v + 256#64) := by
  have cache := site.cache
  have front : frontOf v xs ∈ (v + 408#64) :: s.nodes := by
    have := last_near (v + 408#64) (xs.map Entry.node)
    rw [site.nodes]
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have low : Part (r 4 - 120#64, 120) (r 4 - 120#64, 128) := .head (by omega)
  have copy (z : Word) (mem : z ∈ (v + 256#64) :: s.ring) :
      Copy m heap (z + 40#64) (z + 40#64) 16 := by
    refine changes_copy now.changes ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, (cache.member_link mem front).symm, (cache.member_array mem).symm⟩
    rcases cache.member_part mem with eq | ⟨d, at_, -, eq⟩ <;> rw [eq]
    · exact ((site.off _ (.head _)).mono low).mono_right (part_slice (o := 296) (by omega))
    · exact ((cache.node_off at_ site.off).mono low).mono_right (part_slice (o := 48) (by omega))
  refine cache.ring.same (fun z mem => ?_) fun z mem => ?_
  · have := copy_slice (copy z mem) (o := 8) (k := 8) (by omega)
    rw [BitVec.add_assoc] at this
    exact read_copied this
  · refine read_copied (copy_head (copy z ?_) (by omega))
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto

set_option maxRecDepth 65536 in
/-- The function has taken the entry out of the ring. -/
theorem removeUnlink (site : RemoveNodeSite p lib H v s xs x ys fs r m)
    (now : RemoveCut p lib H fs v s xs x ys r m u heap) :
    Leads p lib ⟨coreAMD64RemoveNodeBase + 126#64, u, g, heap, fs⟩
      (Reached (coreAMD64RemoveNodeBase + 152#64) fs
        (RemoveUnlinked p lib H fs v s xs x ys r m)) := by
  have cache := site.cache
  have stack := site.stack
  have ring := ring_before site now
  have loose := loose_first site
  have own : Owned (reads p) (writes p) 8 (x.node, 120) := (cache.entries x site.mem).own
  have flags : readLE heap (x.node + 64#64) 1 = x.flags :=
    (read_copied (changes_copy now.changes fun q mem => cache.loose_node (loose q mem).1
      site.mem (.head (by omega)))).trans (cache.entries x site.mem).flags
  have byte : x.flags.setWidth 8 = 0#8 ↔ x.flags = 0#64 := by
    unfold RV64.Chain.Entry.flags
    cases x.dirty <;> cases x.fresh <;> decide
  obtain ⟨frame, changes, ⟨slot, row, place⟩, u5⟩ := now
  have setting := frame.setting
  have u3 := frame.u3
  have df := frame.df
  have sub : ∀ d ∈ xs ++ ys, d ∈ s.entries := fun d mem => by
    rw [site.order]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  have code' := setting.code .removeNode
  x_run code' 132 152
  by_cases marked : x.dirty = true ∨ x.fresh = true
  · have nonzero : ¬x.flags.setWidth 8 = 0#8 := fun eq =>
      (x.flags_zero.mp (byte.mp eq)) marked
    rw [ite_eq_right nonzero]
    have mem : x.node + 8#64 ∈ s.ring := (cache.ringed _).mpr ⟨x, site.mem, marked, rfl⟩
    obtain ⟨as, bs, split⟩ := List.append_of_mem mem
    have around := Links.around (split ▸ ring)
    obtain ⟨back, next, -, -⟩ := around
    have ringOnce := cache.ring_once
    have member : x.node + 8#64 ∈ (v + 256#64) :: s.ring := .tail _ mem
    have nearL := last_near (v + 256#64) as
    have memL : as.getLastD (v + 256#64) ∈ (v + 256#64) :: s.ring := by
      rw [split]
      simp only [List.mem_cons, List.mem_append] at nearL ⊢
      tauto
    have memN : bs.headD (v + 256#64) ∈ (v + 256#64) :: s.ring := by
      rw [split]
      cases bs <;> simp
    have once : (((v + 256#64) :: as) ++ (x.node + 8#64) :: bs).Nodup := by
      simpa [split] using ringOnce
    have differL : as.getLastD (v + 256#64) ≠ x.node + 8#64 := fun eq =>
      (List.nodup_append.mp once).2.2 _ nearL _ (.head _) eq
    have differN : bs.headD (v + 256#64) ≠ x.node + 8#64 := fun eq => by
      cases bs with
      | nil => exact (List.nodup_append.mp once).2.2 _ (.head _) _ (.head _) eq
      | cons b bs =>
        exact (List.nodup_cons.mp (List.nodup_append.mp once).2.1).1 (eq ▸ .head _)
    have finish := fun out => cache.unlinked (out := out) ring split
    have kept := fun S out => cache.ring_row (S := S) (out := out) row fun y mem => by
      obtain ⟨d, at_, rfl⟩ := List.mem_map.mp mem
      exact ⟨List.mem_map_of_mem (sub d at_), place d at_ ▸ CacheShape.bucket_lt cache.some _⟩
    have ownL := cache.member_own memL
    have ownN := cache.member_own memN
    have gapN := cache.member_apart memN member differN
    have gapL := cache.member_apart memL member differL
    have cross := cache.next_apart memN memL
    have farL := cache.member_off memL site.off
    have farN := cache.member_off memN site.off
    simp only [nextLink, lastLink, BitVec.add_assoc, BitVec.reduceAdd] at back next gapN gapL
    generalize as.getLastD (v + 256#64) = L at *
    generalize bs.headD (v + 256#64) = N at *
    have parts : ∀ q ∈ [(N + 40#64, 8), (L + 48#64, 8)],
        ∃ z ∈ (v + 256#64) :: s.ring, Part q (z + 40#64, 16) := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨N, memN, .head (by omega)⟩, ⟨L, memL, by region⟩⟩
    have placeN : Owned (reads p) (writes p) 8 (N + 40#64, 8) := by
      have own16 : Owned (reads p) (writes p) 8 (N + 40#64, 16) := ownN
      region
    have placeL : Owned (reads p) (writes p) 8 (L + 48#64, 8) := by
      have own16 : Owned (reads p) (writes p) 8 (L + 40#64, 16) := ownL
      region
    x_run code' 152
    refine leads_pause (known := fun out => Changes [(N + 40#64, 8), (L + 48#64, 8)] heap out ∧
      readLE out (N + 40#64) 8 = L ∧ readLE out (L + 48#64) 8 = N)
      ⟨by region, by x_fact, by x_fact⟩ ?_
    rintro out ⟨more, one, two⟩
    have loose2 := fun q mem => cache.loose_cut (q := q) (.inr (.inr (parts q mem)))
    have still : Frozen (user p) heap out := changes_frozen (p := user p) more (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨placeN.write, placeL.write⟩)
    have same : Copy heap out (r 4 - 64#64) (r 4 - 64#64) 72 := by
      refine changes_copy more ?_
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, by region⟩
    refine reached (?_ : RemoveUnlinked p lib H fs v s xs x ys r m _ _)
    exact ⟨frame.copied still same (by x_keeps) (by x_fact),
      ⟨_, (changes.mono (List.subset_append_left _ _)).trans
        (more.mono (List.subset_append_right _ _)),
        List.forall_mem_append.mpr ⟨fun q mem => (loose q mem).1,
          fun q mem => .inr (.inr (.inr (parts q mem)))⟩,
        List.forall_mem_append.mpr ⟨fun q mem => (loose q mem).2,
          fun q mem => (loose2 q mem).imp fun _ ⟨mem, part⟩ => ⟨.tail _ mem, part⟩⟩⟩,
      ⟨slot, kept _ out more parts, place⟩, finish out more one two, by x_fact⟩
  · have zero : x.flags.setWidth 8 = 0#8 := byte.mpr (x.flags_zero.mpr marked)
    rw [ite_eq_left zero]
    have out : x.node + 8#64 ∉ s.ring := fun mem => by
      obtain ⟨d, at_, flag, eq⟩ := (cache.ringed _).mp mem
      have same : x = d := List.inj_on_of_nodup_map cache.nodes_once site.mem at_
        ((BitVec.add_left_inj _).mp eq)
      exact marked (same ▸ flag)
    refine reached (?_ : RemoveUnlinked p lib H fs v s xs x ys r m _ _)
    exact ⟨frame.copied .refl (fun _ _ => rfl) (by x_keeps) (by x_fact),
      ⟨_, changes, fun q mem => (loose q mem).1, fun q mem => (loose q mem).2⟩,
      ⟨slot, row, place⟩, by rwa [List.erase_of_not_mem out], by x_fact⟩

end BtcLean.Impl.ISA.X86.Chain
