import BtcLean.Impl.ISA.RV64.Chain.BtcdRootStep
import BtcLean.Impl.ISA.RV64.Chain.BtcdTxHashCached
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse

/-!
  # The ids of the transactions of a block as a pool

  The functions that connect a block ask for the ids of its transactions. The first call
  for a transaction fills the cache. The caches and the cached values are one pool of ranges
  here, next to the ranges of the coins.

  Checked claims:
  * `IdsAt.same`: the caches stay while their memory does.
  * `leads_txIds`: the method Hash for one of the transactions.
  * `leads_askId`: a call of this method.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Chain

/-- The structures at `bs` have these transactions. Their caches are nil or right. The cached
values are in the ranges `vs`. -/
structure IdsAt (G : Program) (S : Given) (m : Memory) (bs : List Word) (vs : List (Word × Nat))
    (txs : List Tx) : Prop where
  /-- The transactions. -/
  boxes : List.Forall₂ (BoxAt G S) bs txs
  /-- The caches. -/
  caches : List.Forall₂ (Caches G m vs) bs txs
  /-- The structures do not overlap. -/
  apart : (boxCells bs).Pairwise Apart
  /-- The values do not meet the pointers to them. -/
  clear : ∀ c ∈ boxCells bs, Away c vs

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k i : Nat}
  {w l new ks : List (Word × Nat)} {m m' heap : Memory} {r : Nat → Word} {bs : List Word}
  {vs : List (Word × Nat)} {txs : List Tx} {tx : Tx} {post : State → Prop}

/-- The caches stay while their memory does. -/
theorem IdsAt.same (h : IdsAt G S m bs vs txs) (same : ∀ s ∈ boxCells bs ++ vs, Same s m heap) :
    IdsAt G S heap bs vs txs :=
  { h with
    caches := caches_same h.caches (fun s mem => same s (List.mem_append_left _ mem)) (by simp)
      fun s mem => same s (List.mem_append_right _ mem) }

/-- One structure. -/
theorem IdsAt.box {b : Word} (h : IdsAt G S m bs vs txs) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) : BoxAt G S b tx := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp two
  obtain ⟨lt', eq⟩ := List.getElem?_eq_some_iff.mp one
  exact eq ▸ h.boxes.get lt' lt

/-- The method Hash returns the id of the transaction. It may fill the cache. -/
theorem leads_txIds (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (code : Linked G.p BtcdMerkleRV64.image m) (sizes : Linked G.p BtcdSizesRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8)] (boxCells bs ++ vs) (G.deep + 240) (idCost G tx))
    (able : ∀ s ∈ boxCells bs ++ vs, Able G S s)
    (spill : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8)) (ids : IdsAt G S m bs vs txs)
    (one : bs[i]? = some (r 10)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64TxHashBase, r, m⟩
      (Returned G ⟨btcdRV64TxHashBase, r, m⟩ ([(r 2 + 8#64, 8)] ++ (boxCells bs ++ vs))
        (idCost G tx) fun q heap => ∃ more, IdsAt G S heap bs (vs ++ more) txs ∧
          (∀ s ∈ boxCells bs ++ (vs ++ more), Fresh G m heap (boxCells bs ++ vs) s) ∧
          (q 10, 32) ∈ vs ++ more ∧
          Shown G.p.readable 1 (q 10, 32) ∧ Symbolic.Bytes heap (q 10) tx.txid.bytes) := by
  have mem : (r 10 + 8#64, 24) ∈ boxCells bs :=
    List.mem_map.mpr ⟨_, List.mem_of_getElem? one, rfl⟩
  have box := ids.box one two
  have first : Away (r 2 + 8#64, 8) (boxCells bs ++ vs) := ready.separate.1
  have here : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 8#64, 24)] vs (G.deep + 240)
      (idCost G tx) := { ready with
    able := List.forall_mem_cons.mpr ⟨ready.able _ (.head _), by
      simpa using able _ (List.mem_append_left _ mem)⟩
    held := List.forall_mem_cons.mpr ⟨ready.held _ (.head _), by
      simpa using ready.shown _ (List.mem_append_left _ mem)⟩
    shown := fun s one => ready.shown s (List.mem_append_right _ one)
    separate := by
      exact ⟨away_cons (first _ (List.mem_append_left _ mem)) fun s one =>
        first s (List.mem_append_right _ one), ids.clear _ mem, trivial⟩ }
  have far : Apart (r 2 + 8#64, 8) (r 10, 64) :=
    box_apart (here.able _ (.head _)) box.own (here.separate.1 _ (.head _)) box.own'
  refine (leads_txHash rt msg types types' jumps code sizes here spill far box
    (caches_at ids.caches one two) small).mono fun t back => ?_
  have inner : Covered [(r 2 + 8#64, 8), (r 10 + 8#64, 24)]
      ([(r 2 + 8#64, 8)] ++ (boxCells bs ++ vs)) := by
    simp only [Covered, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨⟨_, .head _, .refl⟩, _, List.mem_append_right _ (List.mem_append_left _ mem),
      .refl⟩
  have kept (s : Word × Nat) (held : Held G (r 2) m s)
      (off : Away s [(r 2 + 8#64, 8), (r 10 + 8#64, 24)]) : Same s m t.mem := fun x hit =>
    back.kept x (held x hit) (outside_iff.mpr fun q one other => off q one x hit other)
  have through (s : Word × Nat) (one : s ∈ vs) : Same s m t.mem := by
    refine kept s (here.shown s one) (away_cons ?_ (away_cons ?_ away_nil))
    · exact (here.separate.1 s (.tail _ one)).symm
    · exact (ids.clear _ mem s one).symm
  obtain ⟨more, result⟩ := back.out
  refine { back with
    kept := fun x safe off => back.kept x safe (outside_iff.mpr fun s one hit => by
      obtain ⟨q, two, part⟩ := inner s one
      exact outside_iff.mp off q two (part x hit))
    out := ⟨more, { ids with
      caches := caches_set ids.caches one two ids.apart (fun c mem' other => ?_)
        (fun s one => List.mem_append_left _ one) through result.caches
      clear := fun c mem' => ?_ }, fun s one => ?_, result.mem, result.shown, result.value⟩ }
  · refine kept c (ready.shown c (List.mem_append_left _ mem')) (away_cons ?_
      (away_cons other.symm away_nil))
    exact (first c (List.mem_append_left _ mem')).symm
  · refine fun s one => (List.mem_append.mp one).elim (ids.clear c mem' s) fun one x hit other => ?_
    obtain ⟨_, bad, _⟩ := (result.fresh s one x other).2.2.2
      (ready.shown c (List.mem_append_left _ mem') x hit).live
    exact nomatch bad
  · rw [← List.append_assoc] at one
    rcases List.mem_append.mp one with one | one
    · exact fun x hit => ⟨(able s one x hit).1, (able s one x hit).2.1,
        back.live x (ready.shown s one x hit).live, fun _ => ⟨s, one, hit⟩⟩
    · exact (result.fresh s one).more (by simp)

/-- A call that asks for an id. The ranges `ks` stay as they are. -/
theorem leads_askId (now : Now G S A sp depth w l new k m)
    (pool : Pool G S A sp l (boxCells bs ++ vs) m) (other : Pool G S A sp l ks m)
    (far : ∀ s ∈ boxCells bs ++ vs, Away s ks) (ids : IdsAt G S m' bs vs txs) (rt : Runtime G)
    (msg : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m') (code : Linked G.p BtcdMerkleRV64.image m')
    (sizes : Linked G.p BtcdSizesRV64.image m') (one : bs[i]? = some (r 10))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31) (stores : Changes w m m')
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread)
    (deep : G.deep + 240 ≤ depth) (sub : Covered [(sp + 8#64, 8)] w)
    (use : Covered [(sp + 8#64, 8)] l) (inner : Covered w l) (cheap : idCost G tx ≤ k)
    (spill : Owned G.p.readable G.p.writable 8 (sp + 8#64, 8))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - idCost G tx) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8)] m' heap →
      Pool G S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ more,
        IdsAt G S heap bs (vs ++ more) txs ∧
        (Pool G S A sp l (boxCells bs ++ (vs ++ more)) heap ∧
          (∀ s ∈ boxCells bs ++ (vs ++ more), Away s ks) ∧
          ∀ s ∈ boxCells bs ++ (vs ++ more), Fresh G A.mem heap (boxCells bs ++ vs) s) ∧
        (q 10, 32) ∈ vs ++ more) ∧ Shown G.p.readable 1 (q 10, 32) ∧
        Symbolic.Bytes heap (q 10) tx.txid.bytes → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64TxHashBase, r, m'⟩ post := by
  subst top
  have ready := now.ready_pool (qs := []) pool stores link rfl thread sub use
    (fun _ mem => nomatch mem) deep cheap ⟨away_nil, trivial⟩
  refine leads_renew (rs := [(r 2 + 8#64, 8)]) now pool other far
    (leads_txIds rt msg types types' jumps code sizes ready
      pool.able spill ids one two small) stores rfl
    thread sub use inner cheap fun q heap top thread was after still spares out frozen => ?_
  obtain ⟨renew, other, same, more, ids, fresh, mem, shown, value⟩ := out
  exact next q heap top thread was after still spares ⟨other, same,
    ⟨more, ids, renew _ fresh, mem⟩, shown, value⟩ frozen

end BtcLean.Impl.ISA.RV64.Go
