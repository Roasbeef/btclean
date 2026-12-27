import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.EntryRun
import BtcLean.Impl.ISA.RV64.Chain.IndexAdd.NewEntry
import BtcLean.Impl.ISA.RV64.Chain.IndexRenewed

/-!
  # A new entry in the index of all headers in Core on RV64

  `AddToBlockIndex` seals the new entry: the program never writes its fields again. The index
  holds after that for the narrower rights.

  Checked claims:
  * `EntryAt.sealed`, `BranchAt.sealed`, `PointersAt.sealed`: entries and sets do not need the
    right to write into the new entry.
  * `Frozen.sealed`: a step that leaves the new entry alone keeps its read-only bytes.
  * `HeaderIndex.grown_name`, `HeaderIndex.grown_has`: the headers in the new index.
  * `HeaderIndexAt.grown`: the index holds with the new entry. Other memory in use is apart from
    the new index, too.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Consensus.Pow (coreChainWork)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The index with the header `x` in the new node `z`, on top of the branch `rest`. The table
has the array for `n` buckets at `b` and the nodes `ks`. -/
def HeaderIndex.grown (I : HeaderIndex) (z : Word) (x : BlockHeader) (rest : Branch)
    (best b : Word) (n : Nat) (ks : List Word) (t : Shape) (key : Word → Word) : HeaderIndex where
  array := b
  buckets := n
  nodes := ks
  head := Function.update I.head z x
  below := Function.update I.below z rest
  best := best
  changed := t
  changedKey := key
  failed := I.failed
  failedKey := I.failedKey

section
variable {p : Permissions} {S : List (Word × Nat)} {a : Word} {x : BlockHeader} {rest es : Branch}
  {m : Memory}

/-- An entry stays an entry under narrower rights. -/
theorem EntryAt.sealed (e : EntryAt p a x rest m) : EntryAt (p.sealed S) a x rest m := by
  obtain ⟨b, start, bytes⟩ := e.hash
  exact { e with
    links := e.links.sealed
    total := e.total.sealed
    fields := e.fields.sealed
    hash := ⟨b, start, { bytes with given := bytes.given.sealed }⟩ }

/-- A branch stays a branch under narrower rights. -/
theorem BranchAt.sealed (b : BranchAt p es m) : BranchAt (p.sealed S) es m := by
  induction es with
  | nil => trivial
  | cons e rest ih => exact ⟨b.1.sealed, ih b.2⟩

/-- A set apart from the sealed ranges can still be used. -/
theorem PointersAt.sealed {ok : Word → Prop} {H : Heap ok} {h : Word} {t : Shape}
    {key : Word → Word} (s : PointersAt p H h t key m)
    (gap : ∀ q ∈ S, ∀ r ∈ setParts h t.list, Apart q r) : PointersAt (p.sealed S) H h t key m :=
  { s with
    object := s.object.sealed fun q mem => gap q mem _ (.head _)
    own := fun x mem => (s.own x mem).sealed fun q inside => gap q inside _ (by
      simp [setParts, mem]) }

end

variable {p : Permissions} {H : Heap (Data p)} {I : HeaderIndex} {c z b y : Word} {n d : Nat}
  {ks : List Word} {x : BlockHeader} {q : Word × Nat} {gone W : List (Word × Nat)}
  {m out : Memory}

/-- A step that leaves the sealed ranges alone keeps all bytes that the program may not write
under the narrower rights. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Wide.Frozen.sealed {S T : List (Word × Nat)}
    {heap : Memory} (same : Frozen p m heap) (step : Since H [] T d m heap)
    (used : ∀ s ∈ S, H.Owned m s.1 s.2) (gap : ∀ s ∈ S, ∀ t ∈ T, Apart t s) :
    Frozen (p.sealed S) m heap := by
  intro a write
  by_cases own : p.writable a
  · have inside : ∃ s ∈ S, Hits s a := by
      by_contra none
      exact write ⟨own, outside_iff.mpr fun s mem hit => none ⟨s, mem, hit⟩⟩
    obtain ⟨s, mem, hit⟩ := inside
    refine (step.keeps a ((used s mem).hit hit) ?_).1
    exact outside_iff.mpr fun t inside other => gap s mem t (by simpa using inside) a other hit
  · exact same a own

/-- The block hashes in the new index. -/
theorem HeaderIndex.grown_name {rest : Branch} {best : Word} {t : Shape} {key : Word → Word} :
    (I.grown z x rest best b n ks t key).name = Function.update I.name z x.hash := by
  funext w
  by_cases same : w = z
  · subst same
    simp [HeaderIndex.name, HeaderIndex.grown]
  · simp [HeaderIndex.name, HeaderIndex.grown, same]

/-- The new index has the new header and the headers of the old index. -/
theorem HeaderIndex.grown_has {rest : Branch} {best : Word} {t : Shape} {key : Word → Word}
    {k : Hash256} (perm : ks.Perm (z :: I.nodes)) (other : z ∉ I.nodes) :
    (I.grown z x rest best b n ks t key).Has k ↔ k = x.hash ∨ I.Has k := by
  have same : (z :: I.nodes).map (Function.update I.name z x.hash) =
      x.hash :: I.nodes.map I.name := by
    rw [List.map_cons, Function.update_self]
    refine congrArg _ (List.map_congr_left fun w mem => Function.update_of_ne ?_ _ _)
    rintro rfl
    exact other mem
  rw [HeaderIndex.Has, HeaderIndex.grown_name, HeaderIndex.Has]
  change k ∈ ks.map _ ↔ _
  rw [(perm.map _).mem_iff, same, List.mem_cons]

/-- The sealed bytes are in the node. -/
private theorem seal_part (_ : Owned p.readable p.writable 16 (z, 200)) :
    ∀ s ∈ entrySeal z, Part s (z, 200) := by
  intro s mem
  simp only [entrySeal, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> region

/-- The index holds after `AddToBlockIndex` has made the entry in the node `z` for the header `x`
on top of the entry in the node `y`. The function changed only the range `q`, the pointer to the
best entry, the links of the table and the set of changed entries. A range in use that was apart
from the index is also apart from the new index. -/
theorem HeaderIndexAt.grown (h : HeaderIndexAt p H c I m) (null : ¬p.readable 0#64)
    (mem : y ∈ I.nodes)
    (new : NewEntry p H (c + 2048#64) I.array I.buckets I.nodes I.name I.changed I.changedKey x
      (I.branch y) I.best (c + 3312#64) m z b n ks gone W d out)
    (parts : W = q :: (c + 3312#64, 8) ::
      (linkParts (c + 2048#64 + 480#64) I.array I.buckets I.nodes ++
        setParts (c + 2048#64 + 128#64) I.changed.list))
    (gap : ∀ s ∈ I.parts c, Apart q s) :
    ∃ t key, HeaderIndexAt (p.sealed (entrySeal z)) H c
        (I.grown z x (I.branch y) (nextBest m I.best (z + 40#64)
          (coreChainWork (x :: (I.branch y).headers))) b n ks t key) out ∧
      ∀ a k, H.Owned m a k → (∀ s ∈ I.parts c, Apart (a, k) s) →
        ∀ s ∈ (I.grown z x (I.branch y) (nextBest m I.best (z + 40#64)
          (coreChainWork (x :: (I.branch y).headers))) b n ks t key).parts c, Apart (a, k) s := by
  have table_at : c + 2048#64 + 480#64 = c + 2528#64 := by rw [BitVec.add_assoc]; rfl
  have set_at : c + 2048#64 + 128#64 = c + 2176#64 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨mid, ⟨t, key, set, which⟩, tableMid, otherMid⟩ := new.set
  have table := new.table
  have old := new.old
  rw [table_at] at table tableMid old parts
  rw [set_at] at set parts
  have null' : ¬(p.sealed (entrySeal z)).readable 0#64 := null
  -- the new node
  have seals := seal_part new.own
  have own := new.own
  have fresh := new.fresh
  have order (w : Word) : w ∈ ks ↔ w = z ∨ w ∈ I.nodes := by
    rw [new.perm.mem_iff, List.mem_cons]
  have outsider : z ∉ I.nodes := fun inside =>
    apart_ne (fresh.apart (h.table.live z inside)) (by decide) (by decide) rfl
  have nodeMid : H.Owned mid z 200 := tableMid (z, 200) (by simp [tableParts, order])
  -- the returned array
  have goneIs (g : Word × Nat) (inside : g ∈ gone) : g = (I.array, 8 * I.buckets) ∧
      Apart (I.array, 8 * I.buckets) (c + 2528#64, 56) := by
    rcases old with rfl | rfl
    · exact absurd inside List.not_mem_nil
    · rw [oldArray] at inside
      split at inside
      · exact absurd inside List.not_mem_nil
      · rename_i other
        refine ⟨List.mem_singleton.mp inside, ?_⟩
        rcases h.table.held with ⟨same, _⟩ | ⟨_, apart⟩
        · exact absurd same other
        · exact apart.symm
  have arrayPart : (I.array, 8 * I.buckets) ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes :=
    .tail _ (.head _)
  have tablePart {s : Word × Nat}
      (inside : s ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes) : s ∈ I.tables c := by
    simp only [I.tables_eq, List.mem_cons, List.mem_append, inside, true_or, or_true]
  have setPart {s : Word × Nat} (inside : s ∈ setParts (c + 2176#64) I.changed.list) :
      s ∈ I.tables c := by
    simp only [I.tables_eq, List.mem_cons, List.mem_append, inside, or_true]
  have nodePart {w : Word} (inside : w ∈ I.nodes) :
      (w, 200) ∈ tableParts (c + 2528#64) I.array I.buckets I.nodes := by
    simp [tableParts, inside]
  -- memory in use that is apart from the old parts is apart from the new ones
  have beyondTable (a : Word) (k : Nat) (used : H.Owned m a k)
      (off : ∀ s ∈ (c + 2528#64, 56) :: tableParts (c + 2528#64) I.array I.buckets I.nodes,
        Apart (a, k) s) :
      ∀ s ∈ (c + 2528#64, 56) :: tableParts (c + 2528#64) b n ks, Apart (a, k) s := by
    intro s inside
    simp only [tableParts, List.mem_cons, List.mem_map] at inside
    rcases inside with rfl | rfl | rfl | ⟨w, inside, rfl⟩
    · exact off _ (.head _)
    · exact off _ (.tail _ (.head _))
    · rcases new.array with ⟨rfl, rfl⟩ | unused
      · exact off _ (.tail _ arrayPart)
      · exact (unused.apart used).symm
    · rcases (order w).mp inside with rfl | inside
      · exact (fresh.apart used).symm
      · exact off _ (.tail _ (nodePart inside))
  have origin (s : Word × Nat) (inside : s ∈ setParts (c + 2176#64) t.list) :
      s ∈ setParts (c + 2176#64) I.changed.list ∨ Unused H mid s := by
    rcases which with ⟨_, rfl, _⟩ | ⟨_, _, a, perm, unused⟩
    · exact .inl inside
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact .inl (.head _)
      · obtain ⟨w, node, rfl⟩ := List.mem_map.mp inside
        rcases List.mem_cons.mp (perm.mem_iff.mp node) with rfl | node
        · exact .inr unused
        · exact .inl (.tail _ (List.mem_map.mpr ⟨w, node, rfl⟩))
  have beyond (a : Word) (k : Nat) (used : H.Owned m a k)
      (off : ∀ s ∈ I.tables c, Apart (a, k) s) :
      ∀ s ∈ (c + 2528#64, 56) :: (tableParts (c + 2528#64) b n ks ++
        setParts (c + 2176#64) t.list), Apart (a, k) s := by
    intro s inside
    rw [← List.cons_append, List.mem_append] at inside
    rcases inside with inside | inside
    · refine beyondTable a k used (fun s inside => off s ?_) s inside
      rcases List.mem_cons.mp inside with rfl | inside
      · rw [I.tables_eq]
        exact .head _
      · exact tablePart inside
    · rcases origin s inside with inside | unused
      · exact off s (setPart inside)
      · exact (unused.apart (otherMid a k used fun g inside =>
          (goneIs g inside).1 ▸ (off _ (tablePart arrayPart)).symm)).symm
  -- what the function changed
  have wrote (r s : Word × Nat) (inside : r ∈ gone ++ W) (stack : Apart q s)
      (slot : Apart (c + 3312#64, 8) s)
      (links : ∀ r ∈ linkParts (c + 2528#64) I.array I.buckets I.nodes, Apart r s)
      (nodes : ∀ r ∈ setParts (c + 2176#64) I.changed.list, Apart r s) : Apart r s := by
    rcases List.mem_append.mp inside with inside | inside
    · exact (goneIs r inside).1 ▸ links _ (.tail _ (.head _))
    · rw [parts] at inside
      simp only [List.mem_cons, List.mem_append] at inside
      rcases inside with rfl | rfl | inside | inside
      · exact stack
      · exact slot
      · exact links r inside
      · exact nodes r inside
  have failedClear (r : Word × Nat) (inside : r ∈ gone ++ W) :
      ∀ s ∈ I.failures c, Apart r s := fun s failed => by
    refine wrote r s inside (gap s (I.failed_part failed))
      (h.slotGap s (List.mem_append_right _ failed)) (fun r inside => ?_)
      fun r inside => (h.failedGap s failed r (setPart inside)).symm
    obtain ⟨a, inside, part⟩ := link_part inside
    exact (h.failedGap s failed a (tablePart inside)).symm.mono part
  have failed := (h.failed.across new.since (fun g inside => by
    rw [(goneIs g inside).1]
    have := h.table.some
    dsimp only
    omega) failedClear)
  -- the sealed bytes
  have sealGap (a : Word) (k : Nat) (off : Apart (z, 200) (a, k)) :
      ∀ s ∈ entrySeal z, Apart s (a, k) := fun s inside => off.mono (seals s inside)
  have setGap : ∀ s ∈ entrySeal z, ∀ r ∈ setParts (c + 2176#64) t.list, Apart s r := by
    intro s inside r node
    refine sealGap r.1 r.2 ?_ s inside
    rcases origin r node with old | unused
    · exact fresh.apart (h.changed.used r old)
    · exact (unused.apart nodeMid).symm
  have failedGap : ∀ s ∈ entrySeal z, ∀ r ∈ I.failures c, Apart s r := fun s inside r node =>
    sealGap r.1 r.2 (fresh.apart (h.failed.used r node)) s inside
  have slotOff (g : Word × Nat) (inside : g ∈ gone) : Apart g (c + 3312#64, 8) := by
    rw [(goneIs g inside).1]
    exact (h.slotGap _ (List.mem_append_left _ (tablePart arrayPart))).symm
  have branches (w : Word) (node : w ∈ I.nodes) :
      BranchAt (p.sealed (entrySeal z)) (I.branch w) out :=
    ((h.entries w node).frozen new.same).sealed
  have slot := h.slot.sealed (sealGap (c + 3312#64) 8 (fresh.apart h.slotTaken))
  have slotTaken : H.Owned out (c + 3312#64) 8 := fun i lt =>
    new.since.used _ (h.slotTaken i lt) (outside_iff.mpr fun g inside hit =>
      slotOff g inside _ hit (hits_offset lt))
  refine ⟨t, key, {
    table := by rwa [HeaderIndex.grown_name]
    entries := fun w node => ?_
    closed := fun w node e inside => ?_
    low := fun w node => ?_
    status := fun w node => ?_
    changed := set.sealed setGap
    failed := failed.sealed failedGap
    marked := fun s inside => ?_
    slot := slot
    slotTaken := slotTaken
    slotValue := new.slot
    bestWork := fun some => ?_
    changedGap := fun s inside => ?_
    failedGap := fun s inside => ?_
    slotGap := fun s inside => ?_ }, fun a k used off s inside => ?_⟩
  · rcases (order w).mp node with rfl | node
    · rw [HeaderIndex.branch]
      simp only [HeaderIndex.grown, Function.update_self]
      exact ⟨new.entry, branches y mem⟩
    · have other : w ≠ z := fun same => outsider (same ▸ node)
      rw [HeaderIndex.branch]
      simp only [HeaderIndex.grown, Function.update_of_ne other]
      exact branches w node
  · have old (e : Word × BlockHeader) (inside : ∃ w ∈ I.nodes, e.1 = w + 40#64) :
        ∃ w ∈ ks, e.1 = w + 40#64 :=
      inside.imp fun w ⟨node, at_⟩ => ⟨(order w).mpr (.inr node), at_⟩
    rcases (order w).mp node with rfl | node
    · simp only [HeaderIndex.grown, Function.update_self] at inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact old _ ⟨y, mem, rfl⟩
      · exact old e (h.closed y mem e inside)
    · have other : w ≠ z := fun same => outsider (same ▸ node)
      simp only [HeaderIndex.grown, Function.update_of_ne other] at inside
      exact old e (h.closed w node e inside)
  · have size : ks.length = I.nodes.length + 1 := new.perm.length_eq
    rcases (order w).mp node with rfl | node
    · simp only [HeaderIndex.grown, Function.update_self, size]
      have := h.low y mem
      simp only [HeaderIndex.branch, List.length_cons]
      omega
    · have other : w ≠ z := fun same => outsider (same ▸ node)
      simp only [HeaderIndex.grown, Function.update_of_ne other, size]
      have := h.low w node
      omega
  · rcases (order w).mp node with rfl | node
    · have status : Owned p.readable p.writable 4 (w + 128#64, 4) := by region
      refine status.sealed fun s inside => ?_
      simp only [entrySeal, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl <;> region
    · have shown := (h.table.nodes w node).shown
      exact (h.status w node).sealed (sealGap _ _ ((fresh.apart (h.table.live w node)).mono_right
        (by region)))
  · obtain ⟨w, node, name, flag⟩ := h.marked s inside
    refine ⟨w, (order w).mpr (.inr node), name, ?_⟩
    have shown := (h.table.nodes w node).shown
    have inner : Part (w + 128#64, 4) (w, 200) := by region
    have copy : Copy m out (w + 128#64) (w + 128#64) 4 := by
      refine keeps_copy new.since.keeps (used_part (h.table.live w node) inner) fun r inside => ?_
      refine wrote r _ inside ((gap _ (I.table_part (nodePart node))).mono_right inner)
        (h.status_apart node _ (.head _)).symm (fun r inside => ?_) fun r inside => ?_
      · exact (h.status_apart node r (.tail _ (List.mem_append_left _ inside))).symm
      · exact (h.changedGap r inside _ (.tail _ (nodePart node))).mono_right inner
    rwa [show readLE out (w + 128#64) 4 = readLE m (w + 128#64) 4 by rv_fact]
  · simp only [HeaderIndex.grown, nextBest] at some ⊢
    split
    · exact given_sealed (s := (z + 80#64, 32)) (by region) (by simp [entrySeal]) (by region)
    · rename_i best
      exact (h.bestWork fun zero => best (.inl zero)).sealed
  · rcases origin s inside with old | unused
    · exact beyondTable s.1 s.2 (h.changed.used s old) (h.changedGap s old)
    · intro r inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact unused.apart (otherMid _ _ h.table.taken fun g inside => by
          rw [(goneIs g inside).1]
          exact (goneIs g inside).2)
      · exact unused.apart (tableMid r inside)
  · rw [HeaderIndex.tables_eq]
    exact beyond s.1 s.2 (h.failed.used s inside) (h.failedGap s inside)
  · rcases List.mem_append.mp inside with inside | inside
    · rw [HeaderIndex.tables_eq] at inside
      exact beyond _ _ h.slotTaken (fun s old => h.slotGap s (List.mem_append_left _ old)) s inside
    · exact h.slotGap s (List.mem_append_right _ inside)
  · rcases List.mem_cons.mp inside with rfl | inside
    · exact off _ (.head _)
    · rcases List.mem_append.mp inside with inside | inside
      · rw [HeaderIndex.tables_eq] at inside
        exact beyond a k used (fun s old => off s (.tail _ (List.mem_append_left _ old))) s inside
      · exact off s (.tail _ (List.mem_append_right _ inside))

end BtcLean.Impl.ISA.RV64.Chain
