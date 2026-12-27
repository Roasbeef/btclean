import BtcLean.Impl.ISA.RV64.Chain.Go.Boxes
import BtcLean.Impl.ISA.RV64.Chain.Go.DeploymentStates
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # The caches of a block and the answers about soft forks

  The function checkBlockContext may fill the caches of the transactions, and it asks for the
  states of soft forks, which btcd keeps in maps. All of this is the stock of the function. The
  lists of `Now` do not have it.

  Checked claims:
  * `StockAt.after`: a call that leaves the maps alone.
  * `StockAt.unseen`: a new object does not meet the answers.
  * `Stock.stores`: writes to other ranges keep the stock.
  * `Stock.hold`: a cached value joins the ranges of `Now`.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The caches of the structures at `bs` are right, see `Boxes`. The answers about soft forks are
in the ranges `ds`. At the start of the function `A` they were in the ranges `old`. -/
structure StockAt (D : DeploymentView) (G : Program) (S : Given) (A : Activation) (sp : Word)
    (l old : List (Word × Nat)) (bs : List Word) (txs : List Tx) (hs more ds : List (Word × Nat))
    (m : Memory) : Prop where
  /-- The caches. They do not meet the answers. -/
  boxes : Boxes G S A sp (l ++ ds) bs txs hs more m
  /-- The function may write the ranges of the answers. -/
  pool : Pool G S A sp l ds m
  /-- The answers. Only their ranges matter. -/
  holds : ∀ m', (∀ s ∈ ds, Same s m m') → D.holds m' ds
  /-- The ranges are new objects or were in use for the answers before. -/
  fresh : ∀ s ∈ ds, Fresh G A.mem m old s

/-- The caches are right, and the answers are in some ranges. -/
def Stock (D : DeploymentView) (G : Program) (S : Given) (A : Activation) (sp : Word)
    (l old : List (Word × Nat)) (bs : List Word) (txs : List Tx) (hs more : List (Word × Nat))
    (m : Memory) : Prop :=
  ∃ ds, StockAt D G S A sp l old bs txs hs more ds m

/-- What a function returns about the answers. -/
def Answers (D : DeploymentView) (G : Program) (m : Memory) (old : List (Word × Nat))
    (heap : Memory) : Prop :=
  ∃ ds, D.holds heap ds ∧ ∀ s ∈ ds, Fresh G m heap old s

variable {D : DeploymentView} {G : Program} {S : Given} {A : Activation} {sp : Word}
  {depth k : Nat} {w l l' new hs more hs' more' rs ds old : List (Word × Nat)} {m m' heap : Memory}
  {bs bs' : List Word} {txs txs' : List Tx} {s : Word × Nat}

/-- No structures have no caches. -/
theorem Boxes.nil : Boxes G S A sp l [] [] [] [] m where
  pool := .nil
  held _ mem := nomatch mem
  away _ mem := nomatch mem
  fresh _ mem := nomatch mem
  clear _ mem := nomatch mem
  apart := .nil
  caches := .nil

/-- What the function returns. -/
theorem Stock.answers (h : Stock D G S A sp l old bs txs hs more m) : Answers D G A.mem old m :=
  h.imp fun _ h => ⟨h.holds m fun _ _ _ _ => rfl, h.fresh⟩

/-- The new caches. -/
theorem Stock.caches (h : Stock D G S A sp l old bs txs hs more m) :
    NewCaches G A.mem hs bs txs more m := by
  obtain ⟨ds, h⟩ := h
  exact ⟨h.boxes.fresh, h.boxes.caches⟩

/-- Some of the pointers to the caches. They meet no known range. -/
theorem Stock.cell_away (h : Stock D G S A sp l old bs txs hs more m) :
    ∀ c ∈ boxCells bs, Away c l := by
  obtain ⟨ds, h⟩ := h
  exact fun c mem t one => h.boxes.pool.away c mem t (List.mem_append_left _ one)

/-- Both lists get longer. -/
theorem covered_both (h : Covered w l) : Covered (w ++ ds) (l ++ ds) := fun s mem => by
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨q, one, part⟩ := h s mem
    exact ⟨q, List.mem_append_left _ one, part⟩
  · exact ⟨s, List.mem_append_right _ mem, .refl⟩

/-- A call that does not write the ranges `ds` keeps the answers. -/
theorem StockAt.after (h : StockAt D G S A sp l old bs txs hs more ds m) (inside : Covered w l)
    (stores : Changes w m m') (now : Now G S A sp depth (w ++ ds) (l ++ ds) new k heap)
    (use : Covered rs l) (spares : Spares (l ++ ds) rs m' heap)
    (boxes : Boxes G S A sp (l ++ ds) bs' txs' hs' more' heap) :
    StockAt D G S A sp l old bs' txs' hs' more' ds heap := by
  have pool := now.pool h.pool.away
  have same s (mem : s ∈ ds) : Same s m heap := fun x hit =>
    (spares s (List.mem_append_right _ mem) x hit (outside_iff.mpr fun q one other => by
      obtain ⟨u, two, part⟩ := use q one
      exact h.pool.away s mem u two x hit (part x other))).trans
        (h.pool.same inside stores s mem x hit)
  exact ⟨boxes, pool, fun m' keep => h.holds m' fun s mem x hit =>
    (keep s mem x hit).trans (same s mem x hit), fun s mem =>
      (h.fresh s mem).last (pool.held s mem)⟩

/-- A range that was not in use before a call does not meet the answers. The caches are gone. -/
theorem StockAt.unseen (h : StockAt D G S A sp l old bs txs hs more ds m)
    (after : StockAt D G S A sp l old bs' txs' hs' more' ds heap) (able : ∀ r ∈ w, Able G S r)
    (stores : Changes w m m') (new : Unseen G m' s) :
    Stock D G S A sp (s :: l) old [] [] [] [] heap := by
  have away : ∀ t ∈ ds, Away t (s :: l) := fun t mem => List.forall_mem_cons.mpr
    ⟨fun x hit other => new x other (h.pool.able t mem x hit).1 (by
      rw [live_same able stores]
      exact h.pool.live t mem x hit), after.pool.away t mem⟩
  exact ⟨ds, .nil, { after.pool with away := away }, after.holds, after.fresh⟩

/-- The storage of a new object was not in use. -/
theorem Fresh.unseen (h : Fresh G m m' [] s) : Unseen G m s := fun x hit _ live => by
  obtain ⟨_, none, _⟩ := (h x hit).2.2.2 live
  exact nomatch none

/-- Writes to other ranges keep the stock. -/
theorem Stock.stores (h : Stock D G S A sp l old bs txs hs more m)
    (now : Now G S A sp depth w l new k m) (stores : Changes w m m') (inside : Covered w l) :
    Stock D G S A sp l old bs txs hs more m' := by
  obtain ⟨ds, h⟩ := h
  have stores' : Changes (w ++ ds) m m' := stores.mono fun _ => List.mem_append_left _
  exact ⟨ds, h.boxes.stores (now.with_pool h.pool).able (covered_both inside) stores',
    h.pool.stores now.able stores, fun m' keep => h.holds m' fun s mem x hit =>
      (keep s mem x hit).trans (h.pool.same inside stores s mem x hit), fun s mem =>
        (h.fresh s mem).last ((h.pool.stores now.able stores).held s mem)⟩

/-- A cached value joins the ranges that the function knows. The other caches are gone. -/
theorem Stock.hold (h : Stock D G S A sp l old bs txs hs more m) (mem : s ∈ hs ++ more) :
    Held G sp m s ∧ Away s l ∧ Stock D G S A sp (s :: l) old [] [] [] [] m := by
  obtain ⟨ds, h⟩ := h
  have away : ∀ t ∈ ds, Away t (s :: l) := fun t one => List.forall_mem_cons.mpr
    ⟨(h.boxes.away s mem t (List.mem_append_right _ one)).symm, h.pool.away t one⟩
  exact ⟨h.boxes.held s mem, fun t one => h.boxes.away s mem t (List.mem_append_left _ one), ds,
    .nil, { h.pool with away := away }, h.holds, h.fresh⟩

/-- An input joins the ranges that the function knows. The caches are gone. -/
theorem Stock.input (h : Stock D G S A sp l old bs txs hs more m) (own : Within S.I s) :
    Stock D G S A sp (s :: l) old [] [] [] [] m :=
  h.imp fun _ h => ⟨.nil, h.pool.input own, h.holds, h.fresh⟩

/-- The caches are gone. -/
theorem Stock.drop (h : Stock D G S A sp l old bs txs hs more m) :
    Stock D G S A sp l old [] [] [] [] m :=
  h.imp fun _ h => { h with boxes := .nil }

/-- The state behind the allocation of the frame. -/
theorem Ready.enter_stock {r : Nat → Word} {ws : List (Word × Nat)} {cost d n : Nat}
    (h : Ready G S r m (ws ++ boxCells bs) (hs ++ ds) depth cost)
    (caches : List.Forall₂ (Caches G m hs) bs txs) (holds : D.holds m ds)
    (same : ∀ {m m' ds}, D.holds m ds → (∀ s ∈ ds, Same s m m') → D.holds m' ds)
    (able : ∀ s ∈ ds, Able G S s) (far : ∀ s ∈ ds, Away s hs) (split : d + n ≤ depth)
    (even : n % 8 = 0) (at_ : sp = r 2 - BitVec.ofNat 64 n) :
    Now G S ⟨r 2, ws ++ boxCells bs ++ ds, cost, m⟩ sp d ((sp, n) :: ws) ((sp, n) :: ws) [] cost
        m ∧
      Stock D G S ⟨r 2, ws ++ boxCells bs ++ ds, cost, m⟩ sp ((sp, n) :: ws) ds bs txs hs [] m := by
  have pool := h.pool able far (n := n) (by omega) at_
  obtain ⟨now, boxes⟩ := h.known.enter_boxes caches split even at_
  have cells s (mem : s ∈ boxCells bs) : s ∈ (sp, n) :: (ws ++ boxCells bs ++ hs) :=
    .tail _ (List.mem_append_left _ (List.mem_append_right _ mem))
  refine ⟨now.widen, ds, ⟨{ boxes.pool with mine := ?_, away := ?_ }, boxes.held, ?_, boxes.fresh,
    boxes.clear, boxes.apart, boxes.caches⟩, pool.less fun s mem => ⟨s, ?_, .refl⟩,
    fun m' keep => same holds keep, fun s mem x hit => ⟨(able s mem x hit).1,
      (able s mem x hit).2.1, (h.shown s (List.mem_append_right _ mem) x hit).live, fun _ =>
        ⟨s, mem, hit⟩⟩⟩
  · exact fun s mem x hit safe off => boxes.pool.mine s mem x hit safe
      (outside_iff.mpr fun q one => outside_iff.mp off q (List.mem_append_left _ one))
  · exact fun s mem t one => (List.mem_append.mp one).elim (boxes.pool.away s mem t) fun one =>
      (pool.away t one s (cells s mem)).symm
  · intro s mem t one
    refine (List.mem_append.mp one).elim (boxes.away s mem t) fun one => (far t one s ?_).symm
    rwa [List.append_nil] at mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (List.mem_append_left _ (List.mem_append_left _ mem))

end BtcLean.Impl.ISA.RV64.Go
