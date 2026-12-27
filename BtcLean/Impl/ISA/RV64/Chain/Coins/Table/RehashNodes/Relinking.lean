import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Site
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.RowPlace

/-!
# The state while the entries of a coin cache move to a new array

Checked claims:

* `Relinking.after`: the frame, the array and the pool survive the changes of the loop.
* `Relinking.key`, `Relinking.words`: the outpoints of the entries and the words of the object
  have their old values.
* `Relinking.placed`, `Relinking.joined`: one more entry is in the new table.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The bucket of a node in a table with `n` buckets. -/
def slotIn (s : CacheShape) (n : Nat) (name : Word → OutPoint) (x : Word) : Nat :=
  (outPointHash s.k0 s.k1 (name x)).toNat % n

/-- The entries `done` are in the new table with the array at `b`. The entries `todo` still have
their old links. The function started in the memory `m`. -/
structure Relinking (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (b : Word) (n : Nat) (name : Word → OutPoint) (r : Nat → Word) (m : Memory)
    (done todo : List Entry) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  frame : CacheRehashFrame p lib H cell (workOf v s) (arrayCost n) r u m heap
  /-- The new array and the pool. -/
  holds : ArrayHolds p H s.pool s.cells s.free s.rest s.links s.chunks n m b heap
  /-- Every entry is in one of the two parts. -/
  perm : (done ++ todo).Perm s.entries
  /-- The new table. -/
  row : RowAt heap b (v + 408#64) n (slotIn s n name) (done.map Entry.node)
  /-- The other entries. -/
  links : ∀ x xs, todo = x :: xs → Chained heap x.node (xs.map Entry.node)
  /-- The bucket of the first entry. -/
  last : ∀ y ∈ done.head?, u 21 = BitVec.ofNat 64 (slotIn s n name y.node)
  /-- The table. -/
  u18 : u 18 = v + 368#64
  /-- The new array. -/
  u19 : u 19 = b
  /-- The new number of buckets. -/
  u20 : u 20 = BitVec.ofNat 64 n
  /-- The word that leads to the first entry. -/
  u22 : u 22 = v + 408#64
  /-- The guard. -/
  u23 : u 23 = cell
  /-- The word for a single bucket. -/
  u24 : u 24 = v + 440#64

/-- What one step of the loop may change. -/
def RelinkRange (v : Word) (s : CacheShape) (b : Word) (n : Nat) (r : Nat → Word)
    (q : Word × Nat) : Prop :=
  q = (r 2 - 192#64, 96) ∨ q = (v + 408#64, 8) ∨ (∃ e ∈ s.entries, q = (e.node, 8)) ∨
    ∃ i < n, q = bucketCell b i

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v b cell a : Word}
  {s : CacheShape} {n : Nat} {name : Word → OutPoint} {r u w : Nat → Word} {m heap out : Memory}
  {done todo xs : List Entry} {x e : Entry} {T : List (Word × Nat)}

/-- The new array was idle memory of the pool, or it was not in use. -/
theorem Relinking.origin (now : Relinking p lib H cell v s b n name r m done todo u heap) :
    Origin H s m (b, 8 * n) := now.holds.2.2.1

/-- The words with links do not overlap. -/
theorem Relinking.zone (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done todo u heap) :
    LinkZone p (v + 408#64) b n s.nodes :=
  site.cache.zone now.holds.1 now.origin (Nat.lt_of_lt_of_le Nat.zero_lt_two site.many)
    site.few site.setting.host.null

/-- The frame, the array and the pool after a step. -/
theorem Relinking.after (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done todo u heap)
    (changes : Changes T heap out) (off : ∀ q ∈ T, RelinkRange v s b n r q) (top : w 2 = u 2)
    (kept : Keeps [3, 4, 25, 26, 27] w u) :
    CacheRehashFrame p lib H cell (workOf v s) (arrayCost n) r w m out ∧
      ArrayHolds p H s.pool s.cells s.free s.rest s.links s.chunks n m b out := by
  obtain ⟨own, mine, origin, -⟩ := id now.holds
  replace origin : Origin H s m (b, 8 * n) := origin
  have stack := site.stack
  have object := site.cache.object
  have few := site.few
  have low : Part (r 2 - 192#64, 96) (r 2 - 4256#64, 4256) := by region
  have frame : Part (r 2 - 96#64, 96) (r 2 - 4256#64, 4256) := by region
  have front : Part (v + 408#64, 8) (v, 456) := by region
  have inside (i : Nat) (lt : i < n) : Part (bucketCell b i) (b, 8 * n) := part_slice (by omega)
  have entry (e : Entry) (at_ : e ∈ s.entries) : (e.node, 8) ∈ workOf v s :=
    .tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, at_, rfl⟩))
  have array (i : Nat) (lt : i < n) : Apart (bucketCell b i) (r 2 - 4256#64, 4256) :=
    (origin.apart (q := (r 2 - 4256#64, 4256)) site.stackTaken fun w mem =>
      site.work_off w (.tail _ (List.mem_append_left _ mem))).mono (inside i lt)
  have writes : ∀ q ∈ T, Span p.writable q.1 q.2 ∧ H.Owned heap q.1 q.2 := by
    intro q mem
    rcases off q mem with rfl | rfl | ⟨e, at_, rfl⟩ | ⟨i, lt, rfl⟩
    · exact ⟨show Span p.writable (r 2 - 192#64) 96 by region,
        now.frame.since.owned (taken_part site.stackTaken low)⟩
    · exact ⟨show Span p.writable (v + 408#64) 8 by region,
        now.frame.since.owned (site.cache.work_taken _ (.head _))⟩
    · have node := (site.cache.entries e at_).own
      exact ⟨by region, now.frame.since.owned (site.cache.work_taken _ (entry e at_))⟩
    · exact ⟨own.write.field _ 8 (by omega), taken_part mine (inside i lt)⟩
  have step := Since.changes changes fun q mem => (writes q mem).2
  refine ⟨now.frame.after site.stackTaken (changes_frozen changes fun q mem => (writes q mem).1)
    step (fun q mem => ?_) (fun q mem => ?_) top kept,
    now.holds.through site.cache.pooled step fun q mem => ?_⟩
  · rcases off q mem with rfl | rfl | ⟨e, at_, rfl⟩ | ⟨i, lt, rfl⟩
    · region
    · exact (site.work_off _ (.head _)).mono_right frame
    · exact (site.work_off _ (entry e at_)).mono_right frame
    · exact (array i lt).mono_right frame
  · rcases off q mem with rfl | rfl | ⟨e, at_, rfl⟩ | ⟨i, lt, rfl⟩
    · exact .inl ⟨_, .head _, low⟩
    · exact .inl ⟨_, .tail _ (.head _), .refl⟩
    · exact .inl ⟨_, .tail _ (entry e at_), .refl⟩
    · rcases origin with ⟨c, mem, whole⟩ | new
      · exact .inl ⟨c, .tail _ (.tail _ (List.mem_append_left _ mem)), (inside i lt).trans whole⟩
      · exact .inr fun x hit => new x (inside i lt x hit)
  · rcases off q mem with rfl | rfl | ⟨e, at_, rfl⟩ | ⟨i, lt, rfl⟩
    · exact .inr (.inr ⟨taken_part site.stackTaken low, fun f mem =>
        (site.pool_off f mem).mono low⟩)
    · exact .inr (.inr ⟨site.cache.work_taken _ (.head _), fun f mem =>
        (site.cache.pool_off f mem).mono (table_slice (o := 408) (by omega))⟩)
    · exact .inr (.inl ⟨e.range, CacheShape.entry_cell at_, .head (by omega)⟩)
    · exact .inl (inside i lt)

/-- The contents of an entry have not changed. -/
theorem Relinking.key (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done todo u heap) (mem : e ∈ s.entries) :
    OutPointAt p (e.node + 8#64) e.key heap := by
  have entry := site.cache.entries e mem
  have low : Part (e.node + 8#64, 36) (e.node, 120) := by region
  refine entry.key.copied (now.frame.since.copy (taken_part entry.taken low) ?_)
  refine List.forall_mem_cons.mpr ⟨?_, site.cache.work_node mem (.head (by omega))⟩
  exact (site.cache.node_off mem site.off).mono_right low

/-- The other words of the object have not changed. -/
theorem Relinking.words (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done todo u heap) {o k : Nat}
    (fit : o + k ≤ 56 ∨ 256 ≤ o ∧ o + k ≤ 408 ∨ 416 ≤ o ∧ o + k ≤ 456) :
    Copy m heap (v + BitVec.ofNat 64 o) (v + BitVec.ofNat 64 o) k := by
  have whole : Part (v + BitVec.ofNat 64 o, k) (v, 456) := part_slice (by omega)
  refine now.frame.since.copy (taken_part site.cache.taken whole) ?_
  refine List.forall_mem_cons.mpr ⟨(site.off _ (.head _)).mono_right whole,
    site.cache.work_object (fit.imp (fun fit => part_slice fit) (Or.imp
      (fun fit => table_slice (by omega)) fun ⟨low, high⟩ => ?_))⟩
  have := part_slice (a := v + 416#64) (n := 40) (o := o - 416) (k := k) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add (n := 64) (x := 416), Nat.add_sub_cancel' low] at this

/-- Fewer registers. -/
theorem keeps_fewer {k k' : List Nat} (kept : Keeps k w u) (less : ∀ i ∈ k', i ∈ k) :
    Keeps k' w u := fun i mem => kept i (less i mem)

/-- The callee-saved registers of the loop. -/
abbrev relinkSaved : List Nat := [3, 4, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The hash function has used the stack. -/
theorem Relinking.called (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done todo u heap)
    (changes : Changes [(r 2 - 192#64, 96)] heap out) (top : w 2 = u 2)
    (kept : Keeps relinkSaved w u) :
    Relinking p lib H cell v s b n name r m done todo w out := by
  have stack := site.stack
  have zone := now.zone site
  have low : Part (r 2 - 192#64, 96) (r 2 - 4256#64, 4256) := by region
  have links (y : Word) (mem : y ∈ (v + 408#64) :: s.nodes) : Copy heap out y y 8 := by
    refine changes_copy changes (List.forall_mem_singleton.mpr (Apart.mono (Apart.symm ?_) low))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact site.work_off _ (.head _)
    · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
      exact site.work_off _ (.tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, at_, rfl⟩)))
  have array : Copy heap out b b (8 * n) := by
    refine changes_copy changes (List.forall_mem_singleton.mpr (Apart.mono (Apart.symm ?_) low))
    exact now.origin.apart (q := (r 2 - 4256#64, 4256)) site.stackTaken fun w mem =>
      site.work_off w (.tail _ (List.mem_append_left _ mem))
  have old (e : Entry) (mem : e ∈ done ++ todo) : e.node ∈ (v + 408#64) :: s.nodes :=
    .tail _ (List.mem_map_of_mem (now.perm.mem_iff.mp mem))
  obtain ⟨frame, holds⟩ := now.after site changes (List.forall_mem_singleton.mpr (.inl rfl)) top
    (keeps_fewer kept (by decide))
  refine ⟨frame, holds, now.perm, now.row.copied (links _ (.head _)) (fun y mem => ?_) array
    (fun y _ => Nat.mod_lt _ zone.some), fun y ys eq => ?_, fun y top => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
    exact links _ (old e (List.mem_append_left _ at_))
  · subst eq
    refine (now.links y ys rfl).copied (links _ (old y (by simp))) fun z mem => ?_
    obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
    exact links _ (old e (by simp [at_]))
  · exact (kept 21 (by decide)).trans (now.last y top)
  · exact (kept 18 (by decide)).trans now.u18
  · exact (kept 19 (by decide)).trans now.u19
  · exact (kept 20 (by decide)).trans now.u20
  · exact (kept 22 (by decide)).trans now.u22
  · exact (kept 23 (by decide)).trans now.u23
  · exact (kept 24 (by decide)).trans now.u24

/-- A list of nodes in another order belongs to the entries in this order. -/
theorem perm_nodes {es : List Entry} {ks : List Word} (order : ks.Perm (es.map Entry.node)) :
    ∃ es' : List Entry, es'.Perm es ∧ es'.map Entry.node = ks := by
  have pairs : List.Forall₂ (fun (x : Word) (e : Entry) => e.node = x) (es.map Entry.node) es := by
    induction es generalizing ks with
    | nil => exact .nil
    | cons e es ih => exact .cons rfl (ih .rfl)
  obtain ⟨es', all, same⟩ := List.perm_comp_forall₂ order pairs
  refine ⟨es', same, ?_⟩
  clear order same pairs
  induction all with
  | nil => rfl
  | cons eq _ ih => rw [List.map_cons, eq, ih]

/-- One more entry is in the new table. -/
private theorem Relinking.advance {ks : List Word} (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done (x :: xs) u heap)
    (changes : Changes T heap out) (off : ∀ q ∈ T, (∃ i < n, q = bucketCell b i) ∨
      ∃ z ∈ (v + 408#64) :: x.node :: done.map Entry.node, q = (z, 8))
    (order : ks.Perm (x.node :: done.map Entry.node))
    (row : RowAt out b (v + 408#64) n (slotIn s n name) ks)
    (last : ∀ z ∈ ks.head?, w 21 = BitVec.ofNat 64 (slotIn s n name z)) (top : w 2 = u 2)
    (kept : Keeps [3, 4, 18, 19, 20, 22, 23, 24, 25, 26, 27] w u) :
    ∃ done', Relinking p lib H cell v s b n name r m done' xs w out := by
  have zone := now.zone site
  obtain ⟨done', perm, rfl⟩ := perm_nodes (es := x :: done) order
  have old (z : Word) (mem : z ∈ (v + 408#64) :: x.node :: done.map Entry.node) :
      z ∈ (v + 408#64) :: s.nodes := by
    have sub : ∀ e ∈ x :: done, e ∈ s.entries := fun e mem => now.perm.mem_iff.mp (by
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      tauto)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · obtain ⟨e, at_, rfl⟩ := (List.mem_map (f := Entry.node) (l := x :: done)).mp mem
      exact .tail _ (List.mem_map_of_mem (sub e at_))
  have once : ((done ++ x :: xs).map Entry.node).Nodup :=
    (now.perm.map Entry.node).nodup_iff.mpr site.cache.nodes_once
  have range : ∀ q ∈ T, RelinkRange v s b n r q := by
    intro q mem
    rcases off q mem with cell | ⟨z, at_, rfl⟩
    · exact .inr (.inr (.inr cell))
    rcases List.mem_cons.mp (old z at_) with rfl | mem
    · exact .inr (.inl rfl)
    · obtain ⟨e, member, rfl⟩ := List.mem_map.mp mem
      exact .inr (.inr (.inl ⟨e, member, rfl⟩))
  obtain ⟨frame, holds⟩ := now.after site changes (w := w) range top (keeps_fewer kept (by decide))
  refine ⟨done', frame, holds, ?_, row, fun y ys eq => ?_, fun y at_ => last _ ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine (perm.append_right xs).trans (.trans ?_ now.perm)
    exact List.perm_middle.symm
  · subst eq
    refine (now.links x _ rfl).2.same fun z mem => ?_
    have at_ : z ∈ (y :: ys).map Entry.node := mem
    refine zone.link_kept changes (.tail _ ?_) fun q inside => ?_
    · obtain ⟨e, member, rfl⟩ := List.mem_map.mp at_
      refine List.mem_map_of_mem (now.perm.mem_iff.mp ?_)
      simp only [List.mem_append, List.mem_cons] at member ⊢
      tauto
    · rcases off q inside with cell | ⟨a, at', rfl⟩
      · exact .inr (.inl cell)
      refine .inl ⟨a, old a at', fun eq => ?_, rfl⟩
      subst eq
      rw [List.map_append, List.map_cons, List.nodup_append] at once
      rcases List.mem_cons.mp at' with rfl | at'
      · obtain ⟨e, at_, eq⟩ := List.mem_map.mp at_
        refine (List.nodup_cons.mp zone.once).1 (eq ▸ List.mem_map_of_mem (now.perm.mem_iff.mp ?_))
        simp only [List.mem_append, List.mem_cons] at at_ ⊢
        tauto
      rcases List.mem_cons.mp at' with rfl | at'
      · exact (List.nodup_cons.mp once.2.1).1 at_
      · exact once.2.2 _ at' _ (.tail _ at_) rfl
  · rw [List.head?_map]
    exact Option.mem_map_of_mem _ at_
  · exact (kept 18 (by decide)).trans now.u18
  · exact (kept 19 (by decide)).trans now.u19
  · exact (kept 20 (by decide)).trans now.u20
  · exact (kept 22 (by decide)).trans now.u22
  · exact (kept 23 (by decide)).trans now.u23
  · exact (kept 24 (by decide)).trans now.u24

/-- The nodes of the new table and the next one. -/
theorem Relinking.near (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done (x :: xs) u heap) :
    LinkZone p (v + 408#64) b n (x.node :: done.map Entry.node) := by
  have zone := now.zone site
  have once : ((done ++ x :: xs).map Entry.node).Nodup :=
    (now.perm.map Entry.node).nodup_iff.mpr site.cache.nodes_once
  rw [List.map_append, List.map_cons, List.nodup_append] at once
  refine zone.fewer (List.nodup_cons.mpr ⟨fun mem => once.2.2 _ mem _ (.head _) rfl, once.1⟩) ?_
  intro y mem
  obtain ⟨e, at_, rfl⟩ := (List.mem_map (f := Entry.node) (l := x :: done)).mp mem
  refine List.mem_map_of_mem (now.perm.mem_iff.mp ?_)
  simp only [List.mem_append, List.mem_cons] at at_ ⊢
  tauto

/-- The bucket of the next entry is empty. The entry becomes the first one of the list. -/
theorem Relinking.placed (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done (x :: xs) u heap)
    (empty : bucketWord heap b (slotIn s n name x.node) = 0#64)
    (changes : Changes (placeCells (v + 408#64) b x.node (slotIn s n name)
      (done.map Entry.node)) heap out)
    (link : readLE out x.node 8 = readLE heap (v + 408#64) 8)
    (first : readLE out (v + 408#64) 8 = x.node)
    (here : bucketWord out b (slotIn s n name x.node) = v + 408#64)
    (head : ∀ y ∈ (done.map Entry.node).head?, bucketWord out b (slotIn s n name y) = x.node)
    (last : w 21 = BitVec.ofNat 64 (slotIn s n name x.node)) (top : w 2 = u 2)
    (kept : Keeps [3, 4, 18, 19, 20, 22, 23, 24, 25, 26, 27] w u) :
    ∃ done', Relinking p lib H cell v s b n name r m done' xs w out := by
  have near := now.near site
  have inside (y : Word) : slotIn s n name y < n := Nat.mod_lt _ near.some
  have row := now.row.placed near inside empty changes link first here head
  refine now.advance site changes (fun q mem => ?_) .rfl row (fun z at_ => ?_) top kept
  · simp only [placeCells, List.mem_cons, List.mem_map, Option.mem_toList] at mem
    rcases mem with rfl | rfl | rfl | ⟨z, -, rfl⟩
    · exact .inr ⟨x.node, by simp, rfl⟩
    · exact .inr ⟨_, .head _, rfl⟩
    · exact .inl ⟨_, inside _, rfl⟩
    · exact .inl ⟨_, inside z, rfl⟩
  · obtain rfl : x.node = z := by simpa using at_
    exact last

/-- The bucket of the next entry has other entries. The entry becomes the first one of the
bucket. -/
theorem Relinking.joined (site : CacheRehashSite p lib H v s n cell r m)
    (now : Relinking p lib H cell v s b n name r m done (x :: xs) u heap)
    (word : bucketWord heap b (slotIn s n name x.node) = a) (used : a ≠ 0#64)
    (changes : Changes [(x.node, 8), (a, 8)] heap out)
    (link : readLE out x.node 8 = readLE heap a 8) (first : readLE out a 8 = x.node)
    (top : w 2 = u 2) (kept : Keeps relinkSaved w u) :
    ∃ done', Relinking p lib H cell v s b n name r m done' xs w out := by
  have near := now.near site
  have inside (y : Word) : slotIn s n name y < n := Nat.mod_lt _ near.some
  obtain ⟨ks', order, row, same⟩ := now.row.joined near inside word used changes link first
  have at_ : a ∈ (v + 408#64) :: done.map Entry.node :=
    word ▸ now.row.word_mem (word.trans_ne used) (inside _)
  refine now.advance site changes ?_ order row (fun z at_ => ?_) top
    (keeps_fewer kept (by decide))
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨.inr ⟨x.node, by simp, rfl⟩, .inr ⟨a, ?_, rfl⟩⟩
    simp only [List.mem_cons] at at_ ⊢
    tauto
  · obtain ⟨y, mem, eq⟩ := same z at_
    rw [List.head?_map] at mem
    obtain ⟨e, top, rfl⟩ := Option.mem_map.mp mem
    exact (kept 21 (by decide)).trans ((now.last e top).trans (congrArg _ eq))

end BtcLean.Impl.ISA.RV64.Chain
