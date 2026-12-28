import BtcLean.Impl.ISA.X86.Chain.Go.BoxDrop
import BtcLean.Impl.ISA.X86.Chain.Go.DeploymentOn
import BtcLean.Impl.ISA.X86.Chain.Go.OwnRun
import BtcLean.Impl.ISA.X86.Chain.Go.Stock

/-!
  # Calls of a function that has caches and answers about soft forks on x86-64

  Checked claims:
  * `leads_stock`: a call that knows neither the caches nor the answers keeps them. A new object
    does not meet the answers.
  * `leads_stockCall`: a call that may fill all caches.
  * `leads_stockDrop`: a call that may leave wrong caches.
  * `leads_stockId`: a call that asks one structure for a hash.
  * `leads_stockAsk`: a call of `deploymentState`. It may change the answers.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Activation BoxId Boxes Caches DeploymentView Fresh Given Held NewCaches Now StockAt Unseen
    boxCells caches_same covered_both covered_front)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {D : DeploymentView} {G : Program} {S : Given} {A : Activation} {sp pc fs : Word}
  {t : Word × Nat} {depth d k cost : Nat} {w l new hs more rs ws old : List (Word × Nat)}
  {m m' : Memory} {r : Nat → Word} {f : Flags} {post : State → Prop}
  {out : (Nat → Word) → Memory → Prop} {bs : List Word} {txs : List BtcLean.Tx}

/-- A call that knows neither the caches nor the answers keeps them. -/
theorem leads_stock (now : Now G.base S A sp depth w (t :: l) new k m)
    (stock : Stock D G.base S A sp t l old bs txs hs more m)
    (call : Leads G.p G.lib ⟨pc, r, f, m', fs⟩ (Returned G ⟨pc, r, f, m', fs⟩ rs cost out))
    (stores : Changes w m m') (inside : Covered w l) (top : r 4 = sp)
    (sub : Covered rs w) (use : Covered rs l) (cheap : cost ≤ k)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - cost) heap → Still S.I S.start heap →
      Spares (t :: l) rs m' heap →
      Stock D G.base S A sp t l old bs txs hs more heap ∧ (∀ s, Unseen G.base m' s →
        Stock D G.base S A sp t (s :: l) old [] [] [] [] heap) ∧ out q heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  obtain ⟨ds, h, slot⟩ := stock
  have able := now.able
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  have part {rs : List (Word × Nat)} : Covered rs (t :: rs) := fun s mem => ⟨s, .tail _ mem, .refl⟩
  refine leads_boxes (now.with_pool (Stock.slot_pool h.pool slot)) h.boxes call
    (stores.mono fun _ => List.mem_append_left _) (covered_both inside) top
    (covered_front sub) (covered_front use) cheap
    fun q g heap top keeps forward was after still spares ⟨boxes, out⟩ frozen => ?_
  have was' := was.drop_pool (l := t :: l)
  have after' := after.drop_pool (l := t :: l)
  have now' : Now G.base S A sp depth (w ++ ds) (l ++ ds) new (k - cost) heap :=
    after.less refl part refl le_rfl le_rfl
  have kept : StockAt D G.base S A sp l old bs txs hs more ds heap :=
    h.after inside stores now' use (fun s mem => spares s (.tail _ mem)) boxes
  exact next q g heap top keeps forward was' after' still
    (fun s mem => spares s (List.mem_append_left _ mem))
    ⟨⟨ds, kept, slot⟩, fun _ new_ => Stock.unseen h kept slot able stores new_, out⟩ frozen

/-- A call that may fill all caches. It may also write the ranges `ws`. -/
theorem leads_stockCall {out : List (Word × Nat) → (Nat → Word) → Memory → Prop}
    (now : Now G.base S A sp depth w (t :: l) new k m)
    (stock : Stock D G.base S A sp t l old bs txs hs more m) (far : Away t (boxCells bs))
    (call : Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost →
      List.Forall₂ (Caches G.base m' (hs ++ more)) bs txs →
      Leads G.p G.lib ⟨pc, r, f, m', fs⟩
        (Returned G ⟨pc, r, f, m', fs⟩ (ws ++ boxCells bs) cost fun q heap =>
          ∃ new, NewCaches G.base m' (hs ++ more) bs txs new heap ∧ out new q heap))
    (stores : Changes w m m') (inside : Covered w l) (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (spot : Covered [(sp, 8)] l) (clear : Away (sp, 8) ws)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : d ≤ depth) (sub : Covered ws w) (use : Covered ws l)
    (apart : ws.Pairwise Apart) (cheap : cost ≤ k)
    (next : ∀ new' q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - cost) heap → Still S.I S.start heap →
      Spares (t :: l) ws m' heap →
      Stock D G.base S A sp t l old bs txs hs (more ++ new') heap ∧ out new' q heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  obtain ⟨ds, h, slot⟩ := stock
  have both := now.with_pool (Stock.slot_pool h.pool slot)
  have stores' : Changes (w ++ ds) m m' := stores.mono fun _ => List.mem_append_left _
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  have part {rs : List (Word × Nat)} : Covered rs (t :: rs) := fun s mem => ⟨s, .tail _ mem, .refl⟩
  refine leads_boxCall both h.boxes far
    (fun ready => call ready (h.boxes.stores both.able (covered_both inside) stores').caches)
    stores' (covered_both inside) link high (covered_front spot) clear forward low_zero high_zero
    top thread deep (covered_front sub) (covered_front use) apart cheap
    fun new' q g heap top keeps forward was after still spares ⟨boxes, out⟩ frozen => ?_
  have was' := was.drop_pool (l := t :: l)
  have after' := after.drop_pool (l := t :: l)
  have now' : Now G.base S A sp depth (w ++ ds) (l ++ ds) new (k - cost) heap :=
    after.less refl part refl le_rfl le_rfl
  have kept : StockAt D G.base S A sp l old bs txs hs (more ++ new') ds heap :=
    h.after inside stores now' use (fun s mem => spares s (.tail _ mem)) boxes
  exact next new' q g heap top keeps forward was' after' still
    (fun s mem x hit off => spares s (by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact .tail _ (List.mem_append_left _ mem)) x hit off)
    ⟨⟨ds, kept, slot⟩, out⟩ frozen

/-- A call that may write the caches. The caller forgets them. -/
theorem leads_stockDrop (now : Now G.base S A sp depth w (t :: l) new k m)
    (stock : Stock D G.base S A sp t l old bs txs hs more m) (far : Away t (boxCells bs))
    (call : Ready G S r m' (ws ++ boxCells bs) (hs ++ more) d cost →
      List.Forall₂ (Caches G.base m' (hs ++ more)) bs txs →
      Leads G.p G.lib ⟨pc, r, f, m', fs⟩
        (Returned G ⟨pc, r, f, m', fs⟩ (ws ++ boxCells bs) cost out))
    (stores : Changes w m m') (inside : Covered w l) (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (spot : Covered [(sp, 8)] l) (clear : Away (sp, 8) ws)
    (forward : Forward r) (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : d ≤ depth) (sub : Covered ws w) (use : Covered ws l)
    (apart : ws.Pairwise Apart) (cheap : cost ≤ k)
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - cost) heap → Still S.I S.start heap →
      Spares (t :: l) ws m' heap →
      Stock D G.base S A sp t l old [] [] [] [] heap ∧ out q heap → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  obtain ⟨ds, h, slot⟩ := stock
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  have part {rs : List (Word × Nat)} : Covered rs (t :: rs) := fun s mem => ⟨s, .tail _ mem, .refl⟩
  refine leads_boxDrop (now.with_pool (Stock.slot_pool h.pool slot)) h.boxes far call
    (stores.mono fun _ => List.mem_append_left _) (covered_both inside) link high
    (covered_front spot) clear forward low_zero high_zero top thread deep (covered_front sub)
    (covered_front use) apart cheap
    fun q g heap top keeps forward was after still spares out frozen => ?_
  have after' := after.drop_pool (l := t :: l)
  have now' : Now G.base S A sp depth (w ++ ds) (l ++ ds) new (k - cost) heap :=
    after.less refl part refl le_rfl le_rfl
  have kept : StockAt D G.base S A sp l old [] [] [] [] ds heap :=
    h.after inside stores now' use (fun s mem => spares s (.tail _ mem)) .nil
  exact next q g heap top keeps forward (was.drop_pool (l := t :: l)) after' still
    (fun s mem x hit off => spares s (by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact .tail _ (List.mem_append_left _ mem)) x hit off)
    ⟨⟨ds, kept, slot⟩, out⟩ frozen

/-- A call that asks the structure at `b` for a hash. -/
theorem leads_stockId {b : Word} {tx : BtcLean.Tx} {i : Nat} {h : BtcLean.Hash256}
    (now : Now G.base S A sp depth w (t :: l) new k m)
    (stock : Stock D G.base S A sp t l old bs txs hs more m) (far : Away t (boxCells bs))
    (one : bs[i]? = some b) (two : txs[i]? = some tx)
    (call : Ready G S r m' [(sp + 8#64, 8), (b + 8#64, 24)] (hs ++ more) d cost →
      Caches G.base m' (hs ++ more) b tx →
      Leads G.p G.lib ⟨pc, r, f, m', fs⟩
        (Returned G ⟨pc, r, f, m', fs⟩ [(sp + 8#64, 8), (b + 8#64, 24)] cost
          fun q heap => ∃ new, IdResult G m' (hs ++ more) b tx h new q heap))
    (stores : Changes w m m') (inside : Covered w l) (link : Canonical (readLE m' sp 8))
    (high : sp.toNat + 8 ≤ G.top) (spot : Covered [(sp, 8)] l)
    (clear : Away (sp, 8) [(sp + 8#64, 8)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (deep : d ≤ depth)
    (sub : Covered [(sp + 8#64, 8)] w) (use : Covered [(sp + 8#64, 8)] l) (cheap : cost ≤ k)
    (next : ∀ new' q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - cost) heap → Still S.I S.start heap →
      Spares (t :: l) [(sp + 8#64, 8)] m' heap →
      Stock D G.base S A sp t l old bs txs hs (more ++ new') heap ∧
        (q 0, 32) ∈ hs ++ more ++ new' ∧ Shown (reads G.p) 1 (q 0, 32) ∧
        Symbolic.Bytes heap (q 0) h.bytes →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m', fs⟩ post := by
  obtain ⟨ds, stock, slot⟩ := stock
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  have part {rs : List (Word × Nat)} : Covered rs (t :: rs) := fun s mem => ⟨s, .tail _ mem, .refl⟩
  refine leads_boxId (now.with_pool (Stock.slot_pool stock.pool slot)) stock.boxes far one two
    call (stores.mono fun _ => List.mem_append_left _) (covered_both inside) link high
    (covered_front spot) clear forward low_zero high_zero top thread deep (covered_front sub)
    (covered_front use) cheap
    fun new' q g heap top keeps forward was after still spares ⟨boxes, out⟩ frozen => ?_
  have was' := was.drop_pool (l := t :: l)
  have after' := after.drop_pool (l := t :: l)
  have now' : Now G.base S A sp depth (w ++ ds) (l ++ ds) new (k - cost) heap :=
    after.less refl part refl le_rfl le_rfl
  have kept : StockAt D G.base S A sp l old bs txs hs (more ++ new') ds heap :=
    stock.after inside stores now' use (fun s mem => spares s (.tail _ mem)) boxes
  exact next new' q g heap top keeps forward was' after' still
    (fun s mem x hit off => spares s (by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .head _
      · exact .tail _ (List.mem_append_left _ mem)) x hit off)
    ⟨⟨ds, kept, slot⟩, out⟩ frozen

/-- A call of `deploymentState`. The caches stay as they are. -/
theorem leads_stockAsk {chain node id : Word} {active : Prop}
    (state : DeploymentOn G S D chain node id active)
    (now : Now G.base S A sp depth w (t :: l) new k m)
    (stock : Stock D G.base S A sp t l old bs txs hs more m) (at0 : r 0 = chain)
    (at3 : r 3 = node) (at1 : r 1 = id) (stores : Changes w m m') (inside : Covered w l)
    (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (spot : Covered [(sp, 8)] l) (clear : Away (sp, 8) [(sp + 8#64, 24)]) (forward : Forward r)
    (low_zero : r 46 = 0#64) (high_zero : r 47 = 0#64) (top : r 4 = sp)
    (thread : r 14 = G.thread) (deep : D.deep ≤ depth) (sub : Covered [(sp + 8#64, 24)] w)
    (use : Covered [(sp + 8#64, 24)] l) (cheap : D.cost ≤ k)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 24))
    (next : ∀ q g heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w (t :: l) new k m' →
      Now G.base S A sp depth w (t :: l) new (k - D.cost) heap → Still S.I S.start heap →
      Spares (t :: l) [(sp + 8#64, 24)] m' heap →
      Stock D G.base S A sp t l old bs txs hs more heap ∧ q 3 = 0#64 ∧
        ((q 0).setWidth 8 = 3#8 ↔ active) → Frozen (user G.p) m' heap →
      Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨deploymentBase, r, f, m', fs⟩ post := by
  subst top
  obtain ⟨ds, h, slot⟩ := stock
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  have part {rs : List (Word × Nat)} : Covered rs (t :: rs) := fun s mem => ⟨s, .tail _ mem, .refl⟩
  have pool := Stock.slot_pool h.pool slot
  have wider {rs : List (Word × Nat)} (h : Covered rs l) : Covered rs (t :: l) := fun s mem => by
    obtain ⟨q, one, inner⟩ := h s mem
    exact ⟨q, .tail _ one, inner⟩
  have ready := ready_pool (qs := []) now pool stores link high clear forward low_zero high_zero
    rfl thread sub (wider use) (fun _ mem => (nomatch mem)) deep cheap
    ⟨fun _ mem => (nomatch mem), trivial⟩
  have wide := now.with_pool pool
  have stores' : Changes (w ++ ds) m m' := stores.mono fun _ => List.mem_append_left _
  have boxes := h.boxes.stores wide.able (covered_both inside) stores'
  have both := (wide.stores stores').with_boxes boxes
  have apart : ∀ s ∈ ds, Away s [(r 4, 8)] := fun s mem u one => by
    obtain rfl := List.mem_singleton.mp one
    obtain ⟨v, two, inner⟩ := spot _ (.head _)
    exact fun x hit other => h.pool.away s mem v two x hit (inner x other)
  refine leads_go both (state.state r f m' fs ds (h.holds m' (h.pool.same inside stores)) ready
    h.pool.able apart spill at0 at3 at1) .refl rfl (fun s mem => ?_) cheap
    fun q g heap top keeps forward was after still spares out frozen => ?_
  · rcases List.mem_cons.mp mem with rfl | mem
    · obtain ⟨q, one, inner⟩ := sub _ (.head _)
      exact ⟨q, List.mem_append_left _ (List.mem_append_left _ one), inner⟩
    · exact ⟨s, List.mem_append_left _ (List.mem_append_right _ mem), .refl⟩
  obtain ⟨error, value, ds', holds, fresh⟩ := out
  have was' := was.drop_boxes
  have after' := after.drop_boxes
  have clear : ∀ o ∈ ds, Away o ((t :: l) ++ (boxCells bs ++ (hs ++ more))) := fun o one u mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact pool.away o one u mem
    · exact ((List.mem_append.mp mem).elim (fun mem => boxes.pool.away u mem) (boxes.away u) o
        (List.mem_append_right _ one)).symm
  have far s (mem : s ∈ ds') : Away s ((t :: l) ++ (boxCells bs ++ (hs ++ more))) :=
    was.away (fresh s mem) (fun q one => ⟨q, (List.mem_append.mp one).elim
      (fun one => List.mem_append_left _ (List.mem_append_left _ one)) (List.mem_append_right _),
      .refl⟩) clear
  have joined s (mem : s ∈ ds') := Now.join was' (after'.drop_pool (l := t :: l)) (fresh s mem)
    (fun o one => ⟨o, List.mem_append_right _ one, .refl⟩)
    fun o one => ⟨o, List.mem_append_right _ one, .refl⟩
  have kept s (mem : s ∈ boxCells bs ++ (hs ++ more)) : Same s m' heap := fun x hit =>
    spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun q one other => by
      rcases List.mem_cons.mp one with rfl | one
      · obtain ⟨u, two, inner⟩ := use _ (.head _)
        exact (List.mem_append.mp mem).elim (fun mem => boxes.pool.away s mem)
          (boxes.away s) u (List.mem_append_left _ two) x hit (inner x other)
      · exact clear q one s (List.mem_append_right _ mem) x other hit)
  have away {s : Word × Nat} (one : Away s (l ++ ds)) (mem : s ∈ boxCells bs ++ (hs ++ more)) :
      Away s (l ++ ds') := fun u two => (List.mem_append.mp two).elim
    (fun two => one u (List.mem_append_left _ two))
    fun two => (far u two s (List.mem_append_right _ mem)).symm
  refine next q g heap top keeps forward (was'.drop_pool (l := t :: l))
    (after'.drop_pool (l := t :: l)) still (fun s mem x hit off =>
    spares s (List.mem_append_left _ (List.mem_append_left _ mem)) x hit (outside_iff.mpr
      fun q one other => ?_)) ⟨⟨ds', ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩,
        fun s mem => far s mem t (.head _)⟩, error, value⟩ frozen
  · rcases List.mem_cons.mp one with rfl | one
    · exact outside_iff.mp off _ (.head _) other
    · exact pool.away q one s mem x other hit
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
  · exact fun s mem u one => far s mem u (List.mem_append_left _ (.tail _ one))
  · exact fun m'' keep => state.same holds keep
  · refine fun s mem => (Fresh.chain (fresh s mem) (fun o one => ?_) fun x live => was.live x live)
    exact (h.fresh o one).last ((h.pool.stores now.able stores).held o one)

end BtcLean.Impl.ISA.X86.Go
