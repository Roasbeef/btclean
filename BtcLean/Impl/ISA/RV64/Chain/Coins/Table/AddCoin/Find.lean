import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Node
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FindNode
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode

/-!
# The lookup of `AddCoin`

Checked claims:

* `StoreNode.quiet`: the new node survives changes of the stack below the frame.
* `storeFind`: the function finds the entry of the outpoint, or the cache has no such entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w x : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {c : Coin}
  {d cell : Word} {r u q : Nat → Word} {m heap out : Memory}

/-- The state after changes of the stack below the saved registers. -/
theorem StoreNode.quiet (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreNode p lib H cell v s o r m x u heap)
    (changes : Changes [(r 2 - 4480#64, 4376)] heap out) (top : q 2 = u 2)
    (kept : Keeps [3, 4, 9, 18, 20, 22, 23, 27] q u) :
    StoreNode p lib H cell v s o r m x q out := by
  obtain ⟨⟨held, u9, u18, u20, u22, u23⟩, free, rest, links, chunks, cache, entry, step, low⟩ :=
    now
  have stack := site.stack
  have part : Part (r 2 - 4480#64, 4376) (r 2 - 4480#64, 4480) := by region
  have offC : ∀ f ∈ s.ranges v, Apart (r 2 - 4480#64, 4480) f := fun f mem =>
    site.off f (List.mem_append_left _ mem)
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken fun f mem => (offC f mem).symm
  have still : Frozen p heap out := changes_frozen changes (by simpa using by region)
  have since : Since H [] [(r 2 - 4480#64, 4376)] 0 heap out := Since.changes (H := H) changes
    (List.forall_mem_singleton.mpr (taken_part takenH part))
  have slotOff := fun f mem => (offH f mem).symm.mono part
  have cache' := cache.through (F := []) since.plain (List.forall_mem_singleton.mpr slotOff)
  have lone : (Entry.blank x o).range ∈ (s.allocated x free rest links chunks).cells :=
    CacheShape.lone_cell (List.mem_append_right _ (.head _))
  have entry' := entry.lone rfl (F := []) since.plain (by simp) (by
    simpa using ((cache.pooled.off (CacheShape.cell_mem lone) fun f mem =>
      slotOff f (.tail _ (List.mem_append_left _ mem))).mono_right (part_slice (o := 8) (k := 112)
        (by omega))))
  refine ⟨⟨held.upper (n := 104) still (changes_copy changes (List.forall_mem_singleton.mpr
    (by region))) top fun i mem => kept i (by revert i; decide),
    (kept 9 (by decide)).trans u9, (kept 18 (by decide)).trans u18,
    (kept 20 (by decide)).trans u20, (kept 22 (by decide)).trans u22,
    (kept 23 (by decide)).trans u23⟩, free, rest, links, chunks, cache', entry',
    step.trans (.beside since still since.room) (List.forall_mem_singleton.mpr
      (.inl ⟨_, List.mem_append_right _ (.head _), part⟩)), copy_trans ?_ low⟩
  exact changes_copy changes (List.forall_mem_singleton.mpr
    ((slotOff _ (.head _)).mono_right (.head (by omega))))

/-- The new node is not on the stack. -/
theorem StoreNode.cellOff (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreNode p lib H cell v s o r m x u heap) :
    Apart (r 2 - 4480#64, 4480) (x, 120) := by
  obtain ⟨-, free, rest, links, chunks, cache, -, step, -⟩ := now
  obtain ⟨-, offH⟩ := step.stays site.stackTaken fun f mem =>
    (site.off f (List.mem_append_left _ mem)).symm
  have lone : (x, 120) ∈ (s.allocated x free rest links chunks).cells :=
    CacheShape.lone_cell (List.mem_append_right _ (.head _))
  exact cache.pooled.off (CacheShape.cell_mem lone) fun f mem =>
    (offH f (.tail _ (List.mem_append_left _ mem))).symm

/-- The registers and the memory before the lookup. -/
structure StoreLook (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) (x : Word) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The new node. -/
  node : StoreNode p lib H cell v s o r m x u heap
  /-- Its address. -/
  u19 : u 19 = x
  /-- The outpoint in the node. -/
  u21 : u 21 = x + 8#64
  /-- The number of the output. -/
  u24 : u 24 = BitVec.signExtend 64 (BitVec.setWidth 32 (readLE heap (x + 40#64) 4))

/-- The cache has no entry for the outpoint. The hash code is in S8 and the bucket is in S9. -/
def StoreMissing (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) (x : Word) (u : Nat → Word)
    (heap : Memory) : Prop :=
  StoreNode p lib H cell v s o r m x u heap ∧ u 19 = x ∧ (∀ e ∈ s.entries, e.key ≠ o) ∧
    u 24 = outPointHash s.k0 s.k1 o ∧ u 25 = BitVec.ofNat 64 (s.bucketOf o) ∧
    u 26 = v + 368#64

/-- The function has found the entry of the outpoint. -/
def StoreFound (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell v : Word)
    (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) (x : Word) (u : Nat → Word)
    (heap : Memory) : Prop :=
  StoreNode p lib H cell v s o r m x u heap ∧ u 19 = x ∧
    ∃ xs e ys, s.entries = xs ++ e :: ys ∧ e.key = o ∧ u 8 = e.node

set_option maxRecDepth 65536 in
/-- The function loads the size of the table. -/
theorem storeSize (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreNode p lib H cell v s o r m (u 10) u heap) :
    Leads p lib ⟨coreRV64AddCoinBase + 94#64, u, heap⟩ (Reached (coreRV64AddCoinBase + 470#64)
      (StoreLook p lib H cell v s o r m (u 10))) := by
  have node := now
  obtain ⟨⟨held, u9, u18, u20, u22, u23⟩, free, rest, links, chunks, cache, entry, step, low⟩ :=
    now
  have code' := held.setting.code .addCoin
  have top := held.top
  have stack := site.stack
  have object := cache.object
  have own : Owned p.readable p.writable 8 (u 10, 120) := entry.own
  have offS := node.cellOff site
  have offV : Apart (r 2 - 4480#64, 4480) (v, 456) := site.off _ (.head _)
  have go (q : Nat → Word) (out : Memory) (changes : Changes [(r 2 - 4480#64, 4376)] heap out)
      (kept : Keeps [2, 3, 4, 9, 18, 20, 22, 23, 27] q u) (q19 : q 19 = u 10)
      (q21 : q 21 = u 10 + 8#64) (q24 : q 24 =
        BitVec.signExtend 64 (BitVec.setWidth 32 (readLE out (u 10 + 40#64) 4))) :
      Leads p lib ⟨coreRV64AddCoinBase + 470#64, q, out⟩ (Reached (coreRV64AddCoinBase + 470#64)
        (StoreLook p lib H cell v s o r m (u 10))) :=
    reached ⟨node.quiet site changes (kept 2 (by decide)) fun i mem => kept i (by
      revert i; decide), q19, q21, q24⟩
  have empty : readLE heap (v + 416#64) 8 = 0#64 → readLE heap (v + 408#64) 8 = 0#64 := by
    intro zero
    have size := cache.size_nat
    rw [zero] at size
    obtain ⟨slot, row, -⟩ := cache.row
    have none : (s.allocated (u 10) free rest links chunks).nodes = [] :=
      List.map_eq_nil_iff.mpr (List.length_eq_zero_iff.mp size.symm)
    have chain := row.chain
    rwa [none] at chain
  clear node cache entry step low held
  rv_run code' 470
  refine leads_branch (fun zero => ?_) fun some => ?_
  · have head := empty zero
    rv_run code' 470
    rv_run code' 470
    exact go _ _ (by rv_fact) (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)
  · rv_run code' 470
    exact go _ _ (by rv_fact) (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- The function computes the hash code and looks in the bucket. -/
theorem storeFind (site : StoreSite p lib H B v coins s w under G o c d cell r m)
    (now : StoreLook p lib H cell v s o r m x u heap) :
    Leads p lib ⟨coreRV64AddCoinBase + 470#64, u, heap⟩ fun t =>
      Reached (coreRV64AddCoinBase + 154#64) (StoreFound p lib H cell v s o r m x) t ∨
      Reached (coreRV64AddCoinBase + 528#64) (StoreMissing p lib H cell v s o r m x) t := by
  obtain ⟨node, u19, u21, u24⟩ := now
  have offS := node.cellOff site
  obtain ⟨⟨held, u9, u18, u20, u22, u23⟩, free, rest, links, chunks, cache, entry, step, low⟩ :=
    id node
  generalize eq : s.allocated x free rest links chunks = t at cache
  have setting := held.setting
  have code' := setting.code .addCoin
  have top := held.top
  have stack := site.stack
  have object := cache.object
  have own : Owned p.readable p.writable 8 (x, 120) := entry.own
  have offV : Apart (r 2 - 4480#64, 4480) (v, 456) := site.off _ (.head _)
  have k0 : _ = s.k0 := cache.k0.trans (eq ▸ rfl)
  have k1 : _ = s.k1 := cache.k1.trans (eq ▸ rfl)
  have count := cache.count
  have point : OutPointAt p (x + 8#64) o heap := entry.key
  have rem : remainder false (outPointHash s.k0 s.k1 o) (BitVec.ofNat 64 t.count) =
      BitVec.ofNat 64 (s.bucketOf o) := by
    subst eq
    exact bucket_rem cache o
  have node' := fun _ : Unit => node
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, -⟩ := id setting.host
  clear node entry step low held cache
  rv_run code'
  rv_call (leads_keyHash (o := o) setting) with q out changes answer
  have code' := setting.code .addCoin
  rv_run code' 508
  rw [rem]
  have all : Changes [(r 2 - 4480#64, 4376)] heap out := by rv_fact
  refine leads_known (known := fun w => w 2 = u 2 ∧ w 19 = x ∧ w 21 = x + 8#64 ∧
    w 24 = outPointHash s.k0 s.k1 o ∧ w 25 = BitVec.ofNat 64 (s.bucketOf o) ∧
    w 26 = v + 368#64 ∧ w 15 = readLE heap (v + 416#64) 8 ∧
    Keeps [3, 4, 9, 18, 20, 22, 23, 27] w u) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro w ⟨w2, w19, w21, w24, w25, w26, w15, same⟩
  have node := (node' ()).quiet site all w2 same
  have offS := node.cellOff site
  obtain ⟨⟨held, -, -, -, -, -⟩, free', rest', links', chunks', cache, entry, step, -⟩ := id node
  have setting := held.setting
  have code' := setting.code .addCoin
  have top := held.top
  have number : readLE out (v + 416#64) 8 = readLE heap (v + 416#64) 8 := by rv_fact
  rw [← number] at w15
  have size := cache.size_nat
  obtain ⟨takenS, offT⟩ := step.stays site.stackTaken fun f mem =>
    (site.off f (List.mem_append_left _ mem)).symm
  clear node' all changes number count k0 k1 point own object offV held step setting answer
  have node' := fun _ : Unit => node
  clear node
  rv_run code'
  refine leads_branch (fun zero => ?_) fun some => ?_
  · refine .done (.inr ⟨by rfl, node' (), w19, fun e mem => ?_, w24, w25, w26⟩)
    rw [zero] at size
    have none : s.entries = [] := List.length_eq_zero_iff.mp size.symm
    rw [none] at mem
    simp at mem
  rv_run code'
  refine leads_known (known := fun q => q 1 = coreRV64AddCoinBase + 520#64 ∧
    q 2 = r 2 - 128#64 ∧
    q 10 = v + 368#64 ∧ q 11 = BitVec.ofNat 64 (s.bucketOf o) ∧ q 12 = x + 8#64 ∧ q 19 = x ∧
    q 24 = outPointHash s.k0 s.k1 o ∧ q 25 = BitVec.ofNat 64 (s.bucketOf o) ∧
    q 26 = v + 368#64 ∧ Keeps [3, 4, 9, 18, 20, 22, 23, 27] q w) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro z ⟨z1, z2, z10, z11, z12, z19, z24, z25, z26, same'⟩
  have part : Part (z 2 - 4176#64, 4176) (r 2 - 4480#64, 4480) := by rw [z2]; region
  have inner : FindSite p lib H v (s.allocated x free' rest' links' chunks') o cell z out := {
    setting := (node' ()).1.held.setting
    link := by rw [z1]; decide
    stack := by rw [z2]; region
    stackTaken := taken_part takenS part
    cache := cache
    off := fun f mem => (offT f mem).symm.mono part
    point := by rw [z12]; exact entry.key
    pointOff := by rw [z12]; exact (offS.mono part).mono_right (part_slice (o := 8) (by omega)) }
  refine (leads_findNode inner z10 z11).bind fun t hold => ?_
  obtain ⟨⟨at_, top', kept'⟩, changes, result⟩ := hold
  obtain ⟨_, q, fin⟩ := t
  dsimp only at at_ top' kept' changes result
  subst at_
  have all : Changes [(r 2 - 4480#64, 4376)] out fin := by
    rw [z2] at changes
    rv_fact
  have node := (node' ()).quiet site all (top'.trans (z2.trans top.symm)) fun i mem =>
    (kept' i (by revert i; decide)).trans (same' i mem)
  have keep {i : Nat} (mem : i ∈ [19, 24, 25, 26]) : q i = z i := kept' i (by revert i; decide)
  have q19 := (keep (by decide)).trans z19
  have q24 := (keep (by decide)).trans z24
  have q25 := (keep (by decide)).trans z25
  have q26 := (keep (by decide)).trans z26
  obtain ⟨⟨held, -, -, -, -, -⟩, free, rest, links, chunks, cache, entry, step, -⟩ := id node
  have code' := held.setting.code .addCoin
  have null := held.setting.host.null
  have node' := fun _ : Unit => node
  clear node step held inner all changes takenS offT offS size
  rw [z1]
  rcases result with ⟨zero, none⟩ | ⟨xs, e, ys, order, key, front⟩
  · rv_run code' 528
    exact .done (.inr ⟨by rfl, node' (), q19, none, q24, q25, q26⟩)
  · have next := (cache.next order).1
    have own := (cache.front order).1
    have nodeOwn : Owned p.readable p.writable 8 (e.node, 120) :=
      (cache.entries e (order ▸ by simp)).own
    generalize frontOf v xs = a at front next own
    have live : a ≠ 0#64 := fun eq => null (by
      have := own.read.2 0 (by omega)
      rwa [eq] at this)
    have live' : e.node ≠ 0#64 := fun eq => null (by
      have := nodeOwn.read.2 0 (by omega)
      rwa [eq] at this)
    clear cache entry
    rv_run code' 154
    rw [ite_eq_right live]
    rv_run code' 154
    rw [ite_eq_right live']
    refine .done (.inl ⟨by rfl, (node' ()).quiet site (Changes.refl) rfl ?_, ?_, xs, e, ys, order,
      key, ?_⟩)
    · rv_keeps
    · rv_fact
    · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
