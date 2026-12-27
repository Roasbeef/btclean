import BtcLean.Impl.ISA.RV64.Chain.Go.BoxDrop
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentOn
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.Go.Stock

/-!
  # Calls of a function that has caches and answers about soft forks

  Checked claims:
  * `leads_stock`: a call that knows neither the caches nor the answers keeps them. A new object
    does not meet the answers.
  * `leads_stockCall`: a call that may fill all caches.
  * `leads_stockDrop`: a call that may leave wrong caches.
  * `leads_stockId`: a call that asks one structure for a hash.
  * `leads_stockAsk`: a call of `deploymentState`. It may change the answers.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {D : DeploymentView} {G : Program} {S : Given} {A : Activation} {sp pc : Word}
  {depth d k cost : Nat} {w l new hs more rs ws old : List (Word × Nat)} {m m' : Memory}
  {r : Nat → Word} {post : State → Prop} {out : (Nat → Word) → Memory → Prop} {bs : List Word}
  {txs : List Tx}

/-- A call that knows neither the caches nor the answers keeps them. -/
theorem leads_stock (now : Now G S A sp depth w l new k m)
    (stock : Stock D G S A sp l old bs txs hs more m)
    (call : Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ rs cost out))
    (stores : Changes w m m') (inside : Covered w l) (top : r 2 = sp) (thread : r 27 = G.thread)
    (sub : Covered rs w) (use : Covered rs l) (cheap : cost ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost) heap → Still S.I S.start heap → Spares l rs m' heap →
      Stock D G S A sp l old bs txs hs more heap ∧ (∀ s, Unseen G m' s →
        Stock D G S A sp (s :: l) old [] [] [] [] heap) ∧ out q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  obtain ⟨ds, h⟩ := stock
  have able := now.able
  exact leads_boxes (now.with_pool h.pool) h.boxes call
    (stores.mono fun _ => List.mem_append_left _) (covered_both inside) top thread
    (covered_front sub) (covered_front use) cheap
    fun q heap top thread was now still spares ⟨boxes, out⟩ frozen =>
      next q heap top thread was.drop_pool now.drop_pool still
        (fun s mem => spares s (List.mem_append_left _ mem))
        ⟨⟨ds, h.after inside stores now use spares boxes⟩, fun _ new =>
          h.unseen (h.after inside stores now use spares boxes) able stores new, out⟩ frozen

/-- A call that may fill all caches. It may also write the ranges `ws`. -/
theorem leads_stockCall {out : List (Word × Nat) → (Nat → Word) → Memory → Prop}
    (now : Now G S A sp depth w l new k m) (stock : Stock D G S A sp l old bs txs hs more m)
    (call : Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost →
      List.Forall₂ (Caches G m' (hs ++ more)) bs txs →
      Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ (ws ++ boxCells bs) cost fun q heap =>
        ∃ new, NewCaches G m' (hs ++ more) bs txs new heap ∧ out new q heap))
    (stores : Changes w m m') (inside : Covered w l) (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : d ≤ depth) (sub : Covered ws w) (use : Covered ws l)
    (apart : ws.Pairwise Apart) (cheap : cost ≤ k)
    (next : ∀ new' q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost) heap → Still S.I S.start heap → Spares l ws m' heap →
      Stock D G S A sp l old bs txs hs (more ++ new') heap ∧ out new' q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  obtain ⟨ds, h⟩ := stock
  have both := now.with_pool h.pool
  have stores' : Changes (w ++ ds) m m' := stores.mono fun _ => List.mem_append_left _
  exact leads_boxCall both h.boxes
    (fun ready => call ready (h.boxes.stores both.able (covered_both inside) stores').caches)
    stores' (covered_both inside) link top thread deep (covered_front sub) (covered_front use) apart
    cheap fun new' q heap top thread was now still spares ⟨boxes, out⟩ frozen =>
      next new' q heap top thread was.drop_pool now.drop_pool still
        (fun s mem => spares s (List.mem_append_left _ mem))
        ⟨⟨ds, h.after inside stores now use spares boxes⟩, out⟩ frozen

/-- A call that may write the caches. The caller forgets them. -/
theorem leads_stockDrop (now : Now G S A sp depth w l new k m)
    (stock : Stock D G S A sp l old bs txs hs more m)
    (call : Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost →
      List.Forall₂ (Caches G m' (hs ++ more)) bs txs →
      Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ (ws ++ boxCells bs) cost out))
    (stores : Changes w m m') (inside : Covered w l) (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : d ≤ depth) (sub : Covered ws w) (use : Covered ws l)
    (apart : ws.Pairwise Apart) (cheap : cost ≤ k)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new (k - cost) heap →
      Still S.I S.start heap → Spares l ws m' heap →
      Stock D G S A sp l old [] [] [] [] heap ∧ out q heap → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  obtain ⟨ds, h⟩ := stock
  exact leads_boxDrop (now.with_pool h.pool) h.boxes call
    (stores.mono fun _ => List.mem_append_left _) (covered_both inside) link top thread deep
    (covered_front sub) (covered_front use) apart cheap
    fun q heap top thread now still spares out frozen =>
      next q heap top thread now.drop_pool still
        (fun s mem => spares s (List.mem_append_left _ mem))
        ⟨⟨ds, h.after inside stores now use spares .nil⟩, out⟩ frozen

/-- A call that asks the structure at `b` for a hash. -/
theorem leads_stockId {b : Word} {tx : Tx} {i : Nat} {h : Hash256}
    (now : Now G S A sp depth w l new k m) (stock : Stock D G S A sp l old bs txs hs more m)
    (one : bs[i]? = some b) (two : txs[i]? = some tx)
    (call : Ready G S r m' [(sp + 8#64, 8), (b + 8#64, 24)] (hs ++ more) d cost →
      Caches G m' (hs ++ more) b tx →
      Leads G.p G.lib ⟨pc, r, m'⟩ (Returned G ⟨pc, r, m'⟩ [(sp + 8#64, 8), (b + 8#64, 24)] cost
        fun q heap => ∃ new, IdResult G m' (hs ++ more) b tx h new q heap))
    (stores : Changes w m m') (inside : Covered w l) (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (deep : d ≤ depth) (sub : Covered [(sp + 8#64, 8)] w)
    (use : Covered [(sp + 8#64, 8)] l) (cheap : cost ≤ k)
    (next : ∀ new' q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - cost) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 8)] m' heap →
      Stock D G S A sp l old bs txs hs (more ++ new') heap ∧
        BoxId G (hs ++ more) h new' q heap →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m'⟩ post := by
  obtain ⟨ds, stock⟩ := stock
  exact leads_boxId (now.with_pool stock.pool) stock.boxes one two call
    (stores.mono fun _ => List.mem_append_left _) (covered_both inside) link top thread deep
    (covered_front sub) (covered_front use) cheap
    fun new' q heap top thread was now still spares ⟨boxes, out⟩ frozen =>
      next new' q heap top thread was.drop_pool now.drop_pool still
        (fun s mem => spares s (List.mem_append_left _ mem))
        ⟨⟨ds, stock.after inside stores now use spares boxes⟩, out⟩ frozen

/-- A call of `deploymentState`. The caches stay as they are. -/
theorem leads_stockAsk {chain node id : Word} {active : Prop}
    (state : DeploymentOn G S D chain node id active) (now : Now G S A sp depth w l new k m)
    (stock : Stock D G S A sp l old bs txs hs more m) (at10 : r 10 = chain) (at11 : r 11 = node)
    (at12 : r 12 = id) (stores : Changes w m m') (inside : Covered w l)
    (link : (r 1).toNat % 2 = 0) (top : r 2 = sp) (thread : r 27 = G.thread) (deep : D.deep ≤ depth)
    (sub : Covered [(sp + 8#64, 24)] w) (use : Covered [(sp + 8#64, 24)] l) (cheap : D.cost ≤ k)
    (spill : Owned G.p.readable G.p.writable 8 (sp + 8#64, 24))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - D.cost) heap → Still S.I S.start heap →
      Spares l [(sp + 8#64, 24)] m' heap →
      Stock D G S A sp l old bs txs hs more heap ∧ q 11 = 0#64 ∧
        (q 10 &&& 255#64 = 3#64 ↔ active) → Frozen G.p m' heap →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨deploymentBase, r, m'⟩ post := by
  subst top
  obtain ⟨ds, h⟩ := stock
  have ready := now.ready_pool (qs := []) h.pool stores link rfl thread sub use nofun deep cheap
    ⟨nofun, trivial⟩
  have wide := now.with_pool h.pool
  have stores' : Changes (w ++ ds) m m' := stores.mono fun _ => List.mem_append_left _
  have boxes := h.boxes.stores wide.able (covered_both inside) stores'
  have both := (wide.stores stores').with_boxes boxes
  refine leads_go both (state.state r m' ds (h.holds m' (h.pool.same inside stores)) ready
    h.pool.able spill at10 at11 at12) .refl rfl thread (fun s mem => ?_) cheap
    fun q heap top thread was after still spares ⟨error, value, ds', holds, fresh⟩ frozen => ?_
  · rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨q, one, part⟩ := sub _ (.head _)
      exact ⟨q, List.mem_append_left _ (List.mem_append_left _ one), part⟩
    · exact ⟨s, List.mem_append_left _ (List.mem_append_right _ mem), .refl⟩
  have was' := was.drop_boxes
  have after' := after.drop_boxes
  have clear : ∀ o ∈ ds, Away o (l ++ (boxCells bs ++ (hs ++ more))) := fun o one t mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.pool.away o one t mem
    · exact ((List.mem_append.mp mem).elim (fun mem => boxes.pool.away t mem) (boxes.away t) o
        (List.mem_append_right _ one)).symm
  have far s (mem : s ∈ ds') : Away s (l ++ (boxCells bs ++ (hs ++ more))) :=
    was.away (fresh s mem) (fun q one => ⟨q, (List.mem_append.mp one).elim
      (fun one => List.mem_append_left _ (List.mem_append_left _ one)) (List.mem_append_right _),
      .refl⟩) clear
  have joined s (mem : s ∈ ds') := Now.join was' after'.drop_pool (fresh s mem)
    (fun o one => ⟨o, List.mem_append_right _ one, .refl⟩)
    fun o one => ⟨o, List.mem_append_right _ one, .refl⟩
  have kept s (mem : s ∈ boxCells bs ++ (hs ++ more)) : Same s m' heap := fun x hit =>
    spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun q one other => by
      rcases List.mem_cons.mp one with rfl | one
      · obtain ⟨u, two, part⟩ := use _ (.head _)
        exact (List.mem_append.mp mem).elim (fun mem => boxes.pool.away s mem)
          (boxes.away s) u (List.mem_append_left _ two) x hit (part x other)
      · exact clear q one s (List.mem_append_right _ mem) x other hit)
  have away {s : Word × Nat} (one : Away s (l ++ ds)) (mem : s ∈ boxCells bs ++ (hs ++ more)) :
      Away s (l ++ ds') := fun t two => (List.mem_append.mp two).elim
    (fun two => one t (List.mem_append_left _ two))
    fun two => (far t two s (List.mem_append_right _ mem)).symm
  refine next q heap top thread was'.drop_pool after'.drop_pool still (fun s mem x hit off =>
    spares s (List.mem_append_left _ (List.mem_append_left _ mem)) x hit (outside_iff.mpr
      fun q one other => ?_)) ⟨⟨ds', ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, error, value⟩ frozen
  · rcases List.mem_cons.mp one with rfl | one
    · exact outside_iff.mp off _ (.head _) other
    · exact h.pool.away q one s mem x other hit
  · exact {
      pool := { boxes.pool with
        held := fun s mem => after.held s (List.mem_append_right _ (List.mem_append_left _ mem))
        away := fun s mem => away (boxes.pool.away s mem) (List.mem_append_left _ mem) }
      held := fun s mem => after.held s (List.mem_append_right _ (List.mem_append_right _ mem))
      away := fun s mem => away (boxes.away s mem) (List.mem_append_right _ mem)
      fresh := fun s mem => (boxes.fresh s mem).last (after.held s (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ mem))))
      clear := boxes.clear
      apart := boxes.apart
      caches := caches_same boxes.caches (fun c mem => kept c (List.mem_append_left _ mem))
        (List.Subset.refl _) fun s mem => kept s (List.mem_append_right _ mem) }
  · exact fun s mem => (joined s mem).able s (.head _)
  · exact fun s mem => (joined s mem).held s (.head _)
  · exact fun s mem => (joined s mem).mine s (.head _)
  · exact fun s mem t one => far s mem t (List.mem_append_left _ one)
  · exact fun m' keep => state.same holds keep
  · refine fun s mem => (Fresh.chain (fresh s mem) (fun o one => ?_) fun x live => was.live x live)
    exact (h.fresh o one).last ((h.pool.stores now.able stores).held o one)

end BtcLean.Impl.ISA.RV64.Go
