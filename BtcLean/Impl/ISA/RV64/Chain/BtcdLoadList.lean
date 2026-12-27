import BtcLean.Impl.ISA.RV64.Chain.BtcdLoadAll
import BtcLean.Impl.ISA.RV64.Chain.BtcdNeedWrite
import BtcLean.Impl.ISA.RV64.Chain.Go.BoxInputs

/-!
  # Loading a list of coins in btcd on RV64

  Two functions collect outpoints in a new array and load their coins from the cache. The array
  does not change after that, so it is an input of the function that loads the coins.

  Checked claims:
  * `leads_callLoad`: a call of `fetchUtxosFromCache` with a new array.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {A : Activation}
  {r : Nat → Word} {m m' : Memory} {n n' depth k room : Nat} {p d v c sp : Word}
  {hs cs w l new : List (Word × Nat)} {bs : List Word} {txs : List Tx} {t : CoinTable}
  {U : OutPoint → Option Coin} {os : List OutPoint} {post : State → Prop}

/-- The array of outpoints becomes an input. -/
theorem NeedAt.input (h : NeedAt G A d room os m) (few : os.length < 2 ^ 31) :
    OutPointsAt G (S.keep m [(d, 36 * room)]) d os where
  shown := ⟨h.cells.aligned, span_of .base .base (by
    have := h.fits
    simp only [BitVec.sub_self, BitVec.toNat_zero]
    omega) h.cells.read⟩
  own := (keep_within (.head _)).part (part_of .base .base (by
    have := h.fits
    simp only [BitVec.sub_self, BitVec.toNat_zero]
    omega))
  keys := h.keys
  few := few

/-- The view has the entries from the cache. The scripts of the new entries and the array of
outpoints lie in the ranges `N`, which never change again. -/
def LoadListResult (G : Program) (S : Given) (V : CoinMapView) (C : CacheView) (m : Memory)
    (p c : Word) (bs : List Word) (txs : List Tx) (hs cs : List (Word × Nat)) (n n' : Nat)
    (U : OutPoint → Option Coin) (x : CoinTable × List OutPoint) (heap : Memory) : Prop :=
  ∃ N hs' cs' es, x.2.map U = es.map coinOf ∧
    BlockCoins G (S.keep heap N) V heap p bs txs hs' (x.1.load (x.2.zip es)) (n + x.2.length) ∧
    C.holds (S.keep heap N) heap c cs' U (n' + x.2.length) ∧
    (∀ s ∈ hs' ++ cs', Fresh G m heap (hs ++ cs) s) ∧ (∀ s ∈ N, Fresh G m heap [] s) ∧
    (∀ s ∈ hs', Away s cs') ∧ ∀ s ∈ hs' ++ cs', Away s N

/-- The caller of the function owned the ranges `hs₀` and `cs₀` before. -/
theorem LoadListResult.trace {heap : Memory} {hs₀ cs₀ : List (Word × Nat)}
    {x : CoinTable × List OutPoint}
    (h : LoadListResult G S V C m p c bs txs hs cs n n' U x heap)
    (first : ∀ s ∈ hs ++ cs, Fresh G m m' (hs₀ ++ cs₀) s) :
    LoadListResult G S V C m p c bs txs hs₀ cs₀ n n' U x heap := by
  obtain ⟨N, hs', cs', es, eq, coins, holds, fresh, more⟩ := h
  exact ⟨N, hs', cs', es, eq, coins, holds, fun s mem => (fresh s mem).trace first, more⟩

/-- The view is at `v`, the cache is at `c`, and the array is at `d`. -/
theorem leads_callLoad (lib : CoinRuntime G V) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m)
    (other : Pool G S A sp l cs m) (array : Pool G S A sp l [(d, 36 * room)] m)
    (far : ∀ s ∈ hs, Away s cs) (off : ∀ s ∈ hs ++ cs, Away s [(d, 36 * room)])
    (code : CoinCode G.p m') (coins : BlockCoins G S V m p bs txs hs t n)
    (holds : C.holds S m c cs U n') (list : NeedAt G A d room os m) (few : os.length < 2 ^ 31)
    (stores : Changes w m m') (link : (r 1).toNat % 2 = 0) (top : r 2 = sp)
    (thread : r 27 = G.thread) (at10 : r 10 = v) (at11 : r 11 = c) (at12 : r 12 = d)
    (at13 : r 13 = BitVec.ofNat 64 os.length) (deep : C.deep + 80 ≤ depth)
    (sub : Covered [(sp + 8#64, 40)] w) (use : Covered [(sp + 8#64, 40)] l)
    (inner : Covered w l) (own : Covered [(v, 8)] l) (cheap : loadAllCost G V C n n' os.length ≤ k)
    (args : Owned G.p.readable G.p.writable 8 (sp + 8#64, 40))
    (view : Shown G.p.readable 8 (v, 8)) (map : readLE m' v 8 = p)
    (clear : Away (sp + 8#64, 40) [(v, 8)])
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → Now G S A sp depth w l new k m' →
      Now G S A sp depth w l new (k - loadAllCost G V C n n' os.length) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 40)] m' heap →
      q 10 = 0#64 ∧ q 11 = 0#64 ∧
        LoadListResult G S V C A.mem p c bs txs hs cs n n' U (t, os) heap →
      Frozen G.p m' heap → Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f2e80#64, r, m'⟩ post := by
  subst top at10 at11 at12
  obtain ⟨vc, vs, rfl, coins, ids, clear'⟩ := coins
  have far₁ : ∀ s ∈ vc ++ cs, Away s ((boxCells bs ++ vs) ++ [(r 12, 36 * room)]) :=
    fun s mem t two => (List.mem_append.mp two).elim (fun two => (List.mem_append.mp mem).elim
      (fun mem => clear' s mem t two) fun mem => (far t (List.mem_append_right _ two) s mem).symm)
      (off s (by simp only [List.mem_append] at mem ⊢; tauto) t)
  have now' := now.stores stores
  have made := list.made.last ((array.stores now.able stores).held _ (.head _))
  have last : ∀ s ∈ [(r 12, 36 * room)], Lasting G m' s := fun s mem =>
    List.mem_singleton.mp mem ▸ made.lasting now.first fun _ mem => nomatch mem
  have same := pool.same inner stores
  have same' := other.same inner stores
  have list' := list.same (array.same inner stores _ (.head _))
    ((array.stores now.able stores).held _ (.head _))
  have grow : Extends S (S.keep m' [(r 12, 36 * room)]) := extends_keep now'.world.still
  have both : Pool G S A (r 2) l (vc ++ cs) m := (pool.join other).sub fun s mem => by
    simp only [List.mem_append] at mem ⊢
    tauto
  have ready := now.ready_pool both stores link rfl thread sub use own deep cheap
    ⟨by simpa using clear, trivial⟩
  have away₁ : ∀ s ∈ [(r 2 + 8#64, 40)], Away s [(r 12, 36 * room)] := fun s mem t one => by
    obtain ⟨q, two, part⟩ := use s mem
    exact fun x hit other' => array.away t one q two x other' (part x hit)
  have base := ((pool.join other).stores now.able stores).fresh A.mem
  refine leads_renew now both (pool.split.2.join array) far₁ (leads_loadAll
    (S := S.keep m' [(r 12, 36 * room)]) (t := t) (p := p) (U := U) (os := os) lib cache
    (grow.coinInputs gl) code (ready.keep last away₁) (fun s mem => (both.able s mem).keep ?_)
    (fun s mem => (both.less own).away s mem) (fun s mem => far s (List.mem_append_left _ mem))
    args view map (grow.coinsIn (coins.same lib.maps fun s mem => same s
      (List.mem_append_left _ mem))) (cache.extend (cache.same holds same') grow)
      (list'.input few) at13) stores rfl thread sub use inner cheap ?_
  · exact off s (by simp only [List.mem_append] at mem ⊢; tauto)
  intro q heap top thread was now still spares out frozen
  obtain ⟨renew, ids', bytes, zero, zero', N, hs', cs', es, eq, coins', holds', fresh₃, fresh₄,
    far₃, away₃⟩ := out
  obtain ⟨-, farL, -⟩ := renew _ fresh₃
  obtain ⟨-, farK, -⟩ := renew N fun s mem => (fresh₄ s mem).more fun _ mem => nomatch mem
  have later : Extends (S.keep m' [(r 12, 36 * room)])
      ((S.keep m' [(r 12, 36 * room)]).keep heap N) := extends_keep fun x own =>
        own.elim (fun own => (still x own).trans (grow.same x own).symm) fun ⟨s, mem, hit⟩ =>
          (bytes s (List.mem_append_right _ mem) x hit).trans
            (array.same inner stores s mem x hit).symm
  have keep : (S.keep m' [(r 12, 36 * room)]).keep heap N = S.keep heap ((r 12, 36 * room) :: N) :=
    keep_keep
  rw [keep] at coins' holds' later
  refine next q heap top thread was now still spares ⟨zero, zero', (r 12, 36 * room) :: N,
    hs' ++ (boxCells bs ++ vs), cs', es, eq, ⟨hs', vs, rfl, coins', later.ids (grow.ids
      (ids.same fun s mem => bytes s (List.mem_append_left _ mem))), fun s mem t two =>
        farL s (List.mem_append_left _ mem) t (List.mem_append_left _ two)⟩, holds',
    fun s mem => ?_, fun s mem => ?_, fun s mem => ?_, fun s mem t two => ?_⟩ frozen
  · have (one : s ∈ hs' ++ cs') : Fresh G A.mem heap _ s := (fresh₃ s one).chain (fun o mem =>
      base o (by simp only [List.mem_append] at mem ⊢; tauto)) now'.live
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact this (List.mem_append_left _ mem)
      · exact (base s (List.mem_append_left _ (List.mem_append_right _ mem))).last
          (ids'.held s (List.mem_append_left _ mem))
    · exact this (List.mem_append_right _ mem)
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact made.last (ids'.held _ (List.mem_append_right _ (.head _)))
    · exact (fresh₄ s mem).chain (fun _ mem => nomatch mem) now'.live
  · exact (List.mem_append.mp mem).elim (far₃ s) fun mem t two =>
      (farL t (List.mem_append_right _ two) s (List.mem_append_left _ mem)).symm
  · have (one : s ∈ hs' ++ cs') : Apart s t := (List.mem_cons.mp two).elim
      (fun eq => eq ▸ farL s one _ (List.mem_append_right _ (.head _))) (away₃ s one t)
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact this (List.mem_append_left _ mem)
      · exact (List.mem_cons.mp two).elim (fun eq => eq ▸ off s (List.mem_append_left _
          (List.mem_append_right _ mem)) _ (.head _)) fun two =>
            (farK t two s (List.mem_append_left _ mem)).symm
    · exact this (List.mem_append_right _ mem)

end BtcLean.Impl.ISA.RV64.Chain
