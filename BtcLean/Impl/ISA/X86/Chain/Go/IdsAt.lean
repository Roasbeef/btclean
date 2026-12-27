import BtcLean.Impl.ISA.RV64.Chain.Go.IdsAt
import BtcLean.Impl.ISA.X86.Chain.BtcdRootStep
import BtcLean.Impl.ISA.X86.Chain.BtcdTxHashCached
import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall
import BtcLean.Impl.ISA.RV64.Chain.Go.Reuse

/-!
  # The ids of the transactions of a block as a pool on x86-64

  The functions that connect a block ask for the ids of its transactions. The first call
  for a transaction fills the cache. `RV64.Go.IdsAt` lists the caches and the cached values.
  They are one pool of ranges, next to the ranges of the coins.

  Checked claims:
  * `leads_txIds`: the method Hash for one of the transactions.
  * `leads_askId`: a call of this method.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Able Activation Fresh Given Held IdsAt Now Pool boxCells caches_at
  caches_set)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Chain

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k i : Nat}
  {w l new ks : List (Word × Nat)} {m m' heap : Memory} {r : Nat → Word} {bs : List Word}
  {vs : List (Word × Nat)} {txs : List Tx} {tx : Tx} {post : State → Prop}
  {g : Flags} {fs : Word}

/-- The method Hash returns the id of the transaction. It may fill the cache. -/
theorem leads_txIds (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S)
    (code : Linked G.p BtcdMerkleAMD64.image m) (sizes : Linked G.p BtcdSizesAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] (boxCells bs ++ vs) (G.deep + 248) (idCost G tx))
    (able : ∀ s ∈ boxCells bs ++ vs, Able G.base S s)
    (apart : ∀ s ∈ boxCells bs ++ vs, Away s [(r 4, 8)])
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8)) (ids : IdsAt G.base S m bs vs txs)
    (one : bs[i]? = some (r 0)) (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64TxHashBase, r, g, m, fs⟩
      (Returned G ⟨btcdAMD64TxHashBase, r, g, m, fs⟩ ([(r 4 + 8#64, 8)] ++ (boxCells bs ++ vs))
        (idCost G tx) fun q heap => ∃ more, IdsAt G.base S heap bs (vs ++ more) txs ∧
          (∀ s ∈ boxCells bs ++ (vs ++ more), Fresh G.base m heap (boxCells bs ++ vs) s) ∧
          (q 0, 32) ∈ vs ++ more ∧
          Shown (reads G.p) 1 (q 0, 32) ∧ Symbolic.Bytes heap (q 0) tx.txid.bytes) := by
  have mem : (r 0 + 8#64, 24) ∈ boxCells bs :=
    List.mem_map.mpr ⟨_, List.mem_of_getElem? one, rfl⟩
  have box := ids.box one two
  have first : Away (r 4 + 8#64, 8) (boxCells bs ++ vs) := ready.separate.1
  have here : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 8#64, 24)] vs (G.deep + 248)
      (idCost G tx) := { ready with
    able := List.forall_mem_cons.mpr ⟨ready.able _ (.head _), by
      simpa using able _ (List.mem_append_left _ mem)⟩
    held := List.forall_mem_cons.mpr ⟨ready.held _ (.head _), by
      simpa using ready.shown _ (List.mem_append_left _ mem)⟩
    shown := fun s one => ready.shown s (List.mem_append_right _ one)
    clear := away_cons (ready.clear _ (.head _))
      (away_cons (apart _ (List.mem_append_left _ mem) _ (.head _)).symm away_nil)
    separate := by
      exact ⟨away_cons (first _ (List.mem_append_left _ mem)) fun s one =>
        first s (List.mem_append_right _ one), ids.clear _ mem, trivial⟩ }
  have far : Apart (r 4 + 8#64, 8) (r 0, 64) :=
    RV64.Chain.box_apart (here.able _ (.head _)) box.own (here.separate.1 _ (.head _)) box.own'
  refine (leads_txHash rt msg types types' code sizes here spill far box
    (caches_at ids.caches one two) small).mono fun t back => ?_
  have inner : Covered [(r 4 + 8#64, 8), (r 0 + 8#64, 24)]
      ([(r 4 + 8#64, 8)] ++ (boxCells bs ++ vs)) := by
    simp only [Covered, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨⟨_, .head _, .refl⟩, _, List.mem_append_right _ (List.mem_append_left _ mem),
      .refl⟩
  have kept (s : Word × Nat) (held : Held G.base (r 4) m s)
      (off : Away s [(r 4 + 8#64, 8), (r 0 + 8#64, 24)]) : Same s m t.mem := fun x hit =>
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
theorem leads_askId (now : Now G.base S A sp depth w l new k m)
    (pool : Pool G.base S A sp l (boxCells bs ++ vs) m) (other : Pool G.base S A sp l ks m)
    (far : ∀ s ∈ boxCells bs ++ vs, Away s ks) (ids : IdsAt G.base S m bs vs txs) (rt : Runtime G)
    (msg : MessageLibrary G) (types : BtcdTypes S) (types' : MerkleTypes S)
    (code : Linked G.p BtcdMerkleAMD64.image m')
    (sizes : Linked G.p BtcdSizesAMD64.image m') (one : bs[i]? = some (r 0))
    (two : txs[i]? = some tx) (small : tx.strippedSize < 2 ^ 31) (stores : Changes w m m')
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 8)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread)
    (deep : G.deep + 248 ≤ depth) (sub : Covered [(sp + 8#64, 8)] w)
    (use : Covered [(sp + 8#64, 8)] l) (inner : Covered w l)
    (own' : Covered [(sp, 8)] l) (cheap : idCost G tx ≤ k)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 8))
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - idCost G tx) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8)] m' heap →
      Pool G.base S A sp l ks heap ∧ (∀ s ∈ ks, Same s m heap) ∧ (∃ more,
        IdsAt G.base S heap bs (vs ++ more) txs ∧
        (Pool G.base S A sp l (boxCells bs ++ (vs ++ more)) heap ∧
          (∀ s ∈ boxCells bs ++ (vs ++ more), Away s ks) ∧
          ∀ s ∈ boxCells bs ++ (vs ++ more), Fresh G.base A.mem heap (boxCells bs ++ vs) s) ∧
        (q 0, 32) ∈ vs ++ more) ∧ Shown (reads G.p) 1 (q 0, 32) ∧
        Symbolic.Bytes heap (q 0) tx.txid.bytes → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64TxHashBase, r, g, m', fs⟩ post := by
  subst top
  replace ids := ids.same (pool.same inner stores)
  have ready := ready_pool now (qs := []) pool stores link high clear forward low_zero high_zero rfl
    thread sub use
    (fun _ mem => nomatch mem) deep cheap ⟨away_nil, trivial⟩
  refine leads_renew (rs := [(r 4 + 8#64, 8)]) now pool other far
    (leads_txIds rt msg types types' code sizes ready
      pool.able (pool.less own').away spill ids one two small) stores rfl
    sub use inner cheap fun q g heap top same forward was after still spares out frozen => ?_
  obtain ⟨renew, other, bytes, more, ids, fresh, mem, shown, value⟩ := out
  exact next q g heap top same forward was after still spares ⟨other, bytes,
    ⟨more, ids, renew _ fresh, mem⟩, shown, value⟩ frozen

end BtcLean.Impl.ISA.X86.Go
