import BtcLean.Impl.ISA.RV64.Chain.Go.Stock
import BtcLean.Impl.ISA.X86.Chain.Go.BoxTactic
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # The caches and the answers about soft forks on x86-64

  The function checkBlockContext may fill the caches of the transactions, and it asks for the
  states of soft forks, which btcd keeps in maps. All of this is the stock of the function, as
  in `RV64.Go.StockAt`. On x86-64 the lists of `Now` also start with the slot of the return
  address. A call pushes its own return address, so this slot needs no part in the lists of the
  stock. The answers only have to stay away from it.

  Checked claims:
  * `Stock.stores`: writes to other ranges keep the stock.
  * `Stock.hold`: a cached value joins the ranges of `Now`.
  * `Ready.enter_stock`: the state behind the allocation of the frame.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go
  (Able Activation Answers Boxes Caches DeploymentView Fresh Given Held NewCaches Now Pool StockAt
    Unseen boxCells covered_both)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The caches are right, and the answers are in some ranges that do not meet the slot `t`. -/
def Stock (D : DeploymentView) (G : RV64.Go.Program) (S : Given) (A : Activation) (sp : Word)
    (t : Word × Nat) (l old : List (Word × Nat)) (bs : List Word) (txs : List BtcLean.Tx)
    (hs more : List (Word × Nat)) (m : Memory) : Prop :=
  ∃ ds, StockAt D G S A sp l old bs txs hs more ds m ∧ ∀ s ∈ ds, Apart s t

variable {D : DeploymentView} {G : RV64.Go.Program} {S : Given} {A : Activation} {sp : Word}
  {depth k : Nat} {t s : Word × Nat} {w l new hs more ds old : List (Word × Nat)}
  {m m' : Memory} {bs : List Word} {txs : List BtcLean.Tx}

/-- What the function returns about the answers. -/
theorem Stock.answers (h : Stock D G S A sp t l old bs txs hs more m) :
    Answers D G A.mem old m := by
  obtain ⟨ds, h, -⟩ := h
  exact ⟨ds, h.holds m fun _ _ _ _ => rfl, h.fresh⟩

/-- The new caches. -/
theorem Stock.caches (h : Stock D G S A sp t l old bs txs hs more m) :
    NewCaches G A.mem hs bs txs more m := by
  obtain ⟨ds, h, -⟩ := h
  exact ⟨h.boxes.fresh, h.boxes.caches⟩

/-- Some of the pointers to the caches. They meet no known range. -/
theorem Stock.cell_away (h : Stock D G S A sp t l old bs txs hs more m) :
    ∀ c ∈ boxCells bs, Away c l := by
  obtain ⟨ds, h, -⟩ := h
  exact fun c mem u one => h.boxes.pool.away c mem u (List.mem_append_left _ one)

/-- A pool that also avoids the slot. -/
theorem Stock.slot_pool (pool : Pool G S A sp l ds m) (slot : ∀ s ∈ ds, Apart s t) :
    Pool G S A sp (t :: l) ds m :=
  { pool with away := fun s mem => List.forall_mem_cons.mpr ⟨slot s mem, pool.away s mem⟩ }

/-- Writes to other ranges keep the stock. -/
theorem Stock.stores (h : Stock D G S A sp t l old bs txs hs more m)
    (now : Now G S A sp depth w (t :: l) new k m) (stores : Changes w m m')
    (inside : Covered w l) : Stock D G S A sp t l old bs txs hs more m' := by
  obtain ⟨ds, h, slot⟩ := h
  have refl {rs : List (Word × Nat)} : Covered rs rs := fun s mem => ⟨s, mem, .refl⟩
  have now' : Now G S A sp depth w l new k m :=
    now.less refl (fun s mem => ⟨s, .tail _ mem, .refl⟩) refl le_rfl le_rfl
  have stores' : Changes (w ++ ds) m m' := stores.mono fun _ => List.mem_append_left _
  exact ⟨ds, ⟨h.boxes.stores (now'.with_pool h.pool).able (covered_both inside) stores',
    h.pool.stores now'.able stores, fun m'' keep => h.holds m'' fun s mem x hit =>
      (keep s mem x hit).trans (h.pool.same inside stores s mem x hit), fun s mem =>
        (h.fresh s mem).last ((h.pool.stores now'.able stores).held s mem)⟩, slot⟩

/-- A cached value joins the ranges that the function knows. The other caches are gone. -/
theorem Stock.hold (h : Stock D G S A sp t l old bs txs hs more m) (mem : s ∈ hs ++ more) :
    Held G sp m s ∧ Away s l ∧ Stock D G S A sp t (s :: l) old [] [] [] [] m := by
  obtain ⟨ds, h, slot⟩ := h
  have away : ∀ u ∈ ds, Away u (s :: l) := fun u one => List.forall_mem_cons.mpr
    ⟨(h.boxes.away s mem u (List.mem_append_right _ one)).symm, h.pool.away u one⟩
  exact ⟨h.boxes.held s mem, fun u one => h.boxes.away s mem u (List.mem_append_left _ one), ds,
    ⟨.nil, { h.pool with away := away }, h.holds, h.fresh⟩, slot⟩

/-- An input joins the ranges that the function knows. The caches are gone. -/
theorem Stock.input (h : Stock D G S A sp t l old bs txs hs more m) (own : Within S.I s) :
    Stock D G S A sp t (s :: l) old [] [] [] [] m := by
  obtain ⟨ds, h, slot⟩ := h
  exact ⟨ds, ⟨.nil, h.pool.input own, h.holds, h.fresh⟩, slot⟩

/-- A range that was not in use before a call does not meet the answers. The caches are gone.
The state `h` is from before the call and `after` from behind it. -/
theorem Stock.unseen {hs' more' : List (Word × Nat)} {bs' : List Word}
    {txs' : List BtcLean.Tx} {heap : Memory}
    (h : StockAt D G S A sp l old bs txs hs more ds m)
    (after : StockAt D G S A sp l old bs' txs' hs' more' ds heap)
    (slot : ∀ s ∈ ds, Apart s t) (able : ∀ r ∈ w, Able G S r) (stores : Changes w m m')
    (new_ : Unseen G m' s) : Stock D G S A sp t (s :: l) old [] [] [] [] heap := by
  have away : ∀ u ∈ ds, Away u (s :: l) := fun u mem => List.forall_mem_cons.mpr
    ⟨fun x hit other => new_ x other (h.pool.able u mem x hit).1 (by
      rw [RV64.Go.live_same able stores]
      exact h.pool.live u mem x hit), after.pool.away u mem⟩
  exact ⟨ds, ⟨.nil, { after.pool with away := away }, after.holds, after.fresh⟩, slot⟩

/-- The ranges that calls leave alone can be listed in another order. -/
theorem Now.relist {w l l' new : List (Word × Nat)} {d : Nat}
    (h : Now G S A sp d w l new k m) (sub : l' ⊆ l) : Now G S A sp d w l' new k m :=
  { h with held := fun r mem => h.held r (sub mem) }

/-- A range can move to the head of this list. -/
theorem Now.slot_front {w l new : List (Word × Nat)} {d : Nat} (pre : List (Word × Nat))
    (h : Now G S A sp d w (pre ++ t :: l) new k m) : Now G S A sp d w (t :: (pre ++ l)) new k m :=
  Now.relist h List.perm_middle.symm.subset

/-- The state behind the allocation of the frame. -/
theorem Ready.enter_stock {G : Program} {r : Nat → Word} {ws : List (Word × Nat)}
    {cost d n : Nat} (h : Ready G S r m (ws ++ boxCells bs) (hs ++ ds) depth cost)
    (caches : List.Forall₂ (Caches G.base m hs) bs txs) (holds : D.holds m ds)
    (same : ∀ {m m' ds}, D.holds m ds → (∀ s ∈ ds, Same s m m') → D.holds m' ds)
    (able : ∀ s ∈ ds, Able G.base S s) (far : ∀ s ∈ ds, Away s hs)
    (slot : ∀ s ∈ ds, Apart s (r 4, 8)) (split : d + n ≤ depth) (even : n % 8 = 0)
    (at_ : sp = r 4 - BitVec.ofNat 64 n) :
    Now G.base S ⟨r 4, ws ++ boxCells bs ++ ds, cost, m⟩ sp d ((sp, n) :: ws)
        ((r 4, 8) :: (sp, n) :: ws) [] cost m ∧
      Stock D G.base S ⟨r 4, ws ++ boxCells bs ++ ds, cost, m⟩ sp (r 4, 8) ((sp, n) :: ws) ds
        bs txs hs [] m := by
  have pool := h.pool able (fun s mem => List.forall_mem_cons.mpr ⟨slot s mem, far s mem⟩)
    (n := n) (by omega) at_
  obtain ⟨now, boxes⟩ := h.known.enter_boxes caches split even at_
  have cells s (mem : s ∈ boxCells bs) : s ∈ (sp, n) :: (ws ++ boxCells bs ++ (r 4, 8) :: hs) :=
    .tail _ (List.mem_append_left _ (List.mem_append_right _ mem))
  refine ⟨now.widen, ds, ⟨⟨{ boxes.pool with mine := ?_, away := ?_ }, boxes.held, ?_,
    boxes.fresh, boxes.clear, boxes.apart, boxes.caches⟩, pool.less fun s mem => ⟨s, ?_, .refl⟩,
    fun m' keep => same holds keep, fun s mem x hit => ⟨(able s mem x hit).1,
      (able s mem x hit).2.1, (h.shown s (List.mem_append_right _ mem) x hit).live, fun _ =>
        ⟨s, mem, hit⟩⟩⟩, slot⟩
  · exact fun s mem x hit safe off => boxes.pool.mine s mem x hit safe
      (outside_iff.mpr fun q one => outside_iff.mp off q (List.mem_append_left _ one))
  · exact fun s mem u one => (List.mem_append.mp one).elim (boxes.pool.away s mem u) fun one =>
      (pool.away u one s (cells s mem)).symm
  · intro s mem u one
    refine (List.mem_append.mp one).elim (boxes.away s mem u) fun one => (far u one s ?_).symm
    rwa [List.append_nil] at mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · exact .tail _ (List.mem_append_left _ (List.mem_append_left _ mem))

end BtcLean.Impl.ISA.X86.Go
