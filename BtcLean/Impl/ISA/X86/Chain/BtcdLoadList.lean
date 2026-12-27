import BtcLean.Impl.ISA.RV64.Chain.BtcdLoadList
import BtcLean.Impl.ISA.X86.Chain.BtcdLoadAll

/-!
  # Loading a list of coins in btcd on x86-64

  Two functions collect outpoints in a new array and load their coins from the cache. The array
  does not change after that, so it is an input of the function that loads the coins.

  Checked claims:
  * `leads_callLoad`: a call of `fetchUtxosFromCache` with a new array.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CacheView CoinMapView Extends Fresh Given
  Lasting Now Pool boxCells extends_keep keep_keep)
open BtcLean.Impl.ISA.RV64.Chain (LoadListResult NeedAt)
open BtcLean.Impl.ISA.RV64.Wide (Keeps Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {V : CoinMapView} {C : CacheView} {A : Activation}
  {r : Nat → Word} {m m' : Memory} {n n' depth k room : Nat} {p d v c sp : Word}
  {hs cs w l new : List (Word × Nat)} {bs : List Word} {txs : List Tx} {t : CoinTable}
  {U : OutPoint → Option Coin} {os : List OutPoint} {post : State → Prop}
  {g : Flags} {fs : Word}

/-- The view is at `v`, the cache is at `c`, and the array is at `d`. -/
theorem leads_callLoad (lib : CoinRuntime G V) (cache : CacheLibrary G C) (gl : CoinInputs G S)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l hs m)
    (other : Pool G.base S A sp l cs m) (array : Pool G.base S A sp l [(d, 36 * room)] m)
    (far : ∀ s ∈ hs, Away s cs) (off : ∀ s ∈ hs ++ cs, Away s [(d, 36 * room)])
    (code : CoinCode G m') (coins : BlockCoins G.base S V m p bs txs hs t n)
    (holds : C.holds S m c cs U n') (list : NeedAt G.base A d room os m) (few : os.length < 2 ^ 31)
    (stores : Changes w m m') (link : Canonical (readLE m' sp 8)) (high : sp.toNat + 8 ≤ G.top)
    (clear : Away (sp, 8) [(sp + 8#64, 40)]) (forward : Forward r) (low_zero : r 46 = 0#64)
    (high_zero : r 47 = 0#64) (top : r 4 = sp) (thread : r 14 = G.thread) (at0 : r 0 = v)
    (at3 : r 3 = c) (at1 : r 1 = d) (at7 : r 7 = BitVec.ofNat 64 os.length)
    (deep : C.deep + 88 ≤ depth)
    (sub : Covered [(sp + 8#64, 40)] w) (use : Covered [(sp + 8#64, 40)] l)
    (inner : Covered w l) (own : Covered [(v, 8)] l)
    (own' : Covered [(sp, 8)] l) (cheap : loadAllCost G V C n n' os.length ≤ k)
    (args : Owned (reads G.p) (writes G.p) 8 (sp + 8#64, 40))
    (view : Shown (reads G.p) 8 (v, 8)) (map : readLE m' v 8 = p)
    (beside : Away (sp + 8#64, 40) [(v, 8)])
    (next : ∀ q g' heap, q 4 = r 4 + 8#64 → Keeps savedGo q r → Forward q →
      Now G.base S A sp depth w l new k m' →
      Now G.base S A sp depth w l new (k - loadAllCost G V C n n' os.length) heap →
      Still S.I S.start heap → Spares l [(sp + 8#64, 40)] m' heap →
      q 0 = 0#64 ∧ q 3 = 0#64 ∧
        LoadListResult G.base S V C A.mem p c bs txs hs cs n n' U (t, os) heap →
      Frozen (user G.p) m' heap → Leads G.p G.lib ⟨readLE m' (r 4) 8, q, g', heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c0840#64, r, g, m', fs⟩ post := by
  subst top at0 at3 at1
  obtain ⟨vc, vs, rfl, coins, ids, clear'⟩ := coins
  have far₁ : ∀ s ∈ vc ++ cs, Away s ((boxCells bs ++ vs) ++ [(r 1, 36 * room)]) :=
    fun s mem t two => (List.mem_append.mp two).elim (fun two => (List.mem_append.mp mem).elim
      (fun mem => clear' s mem t two) fun mem => (far t (List.mem_append_right _ two) s mem).symm)
      (off s (by simp only [List.mem_append] at mem ⊢; tauto) t)
  have now' := now.stores stores
  have made := list.made.last ((array.stores now.able stores).held _ (.head _))
  have last : ∀ s ∈ [(r 1, 36 * room)], Lasting G.base m' s := fun s mem =>
    List.mem_singleton.mp mem ▸ made.lasting now.first fun _ mem => nomatch mem
  have same := pool.same inner stores
  have same' := other.same inner stores
  have list' := list.same (array.same inner stores _ (.head _))
    ((array.stores now.able stores).held _ (.head _))
  have grow : Extends S (S.keep m' [(r 1, 36 * room)]) := extends_keep now'.world.still
  have both : Pool G.base S A (r 4) l (vc ++ cs) m := (pool.join other).sub fun s mem => by
    simp only [List.mem_append] at mem ⊢
    tauto
  have ready := ready_pool now both stores link high clear forward low_zero high_zero rfl
    thread sub use own deep cheap ⟨by simpa using beside, trivial⟩
  have away₁ : ∀ s ∈ [(r 4 + 8#64, 40)], Away s [(r 1, 36 * room)] := fun s mem t one => by
    obtain ⟨q, two, part⟩ := use s mem
    exact fun x hit other' => array.away t one q two x other' (part x hit)
  have base := ((pool.join other).stores now.able stores).fresh A.mem
  refine leads_renew (rs := [(r 4 + 8#64, 40)]) now both (pool.split.2.join array) far₁
    (leads_loadAll (S := S.keep m' [(r 1, 36 * room)]) (t := t) (p := p) (U := U) (os := os) lib
    cache (coinInputs_more grow gl) code (ready.keep last away₁)
    (fun s mem => (both.able s mem).keep ?_)
    (fun s mem => (both.less (qs := [(r 4, 8), (r 0, 8)]) ?_).away s mem)
    (fun s mem => far s (List.mem_append_left _ mem)) args view map
    (grow.coinsIn (coins.same lib.maps fun s mem => same s
      (List.mem_append_left _ mem))) (cache.extend (cache.same holds same') grow)
      (list'.input few) at7) stores rfl sub use inner cheap ?_
  · exact off s (by simp only [List.mem_append] at mem ⊢; tauto)
  · exact List.forall_mem_cons.mpr ⟨own' _ (.head _), own⟩
  intro q g heap top saved forward was now still spares out frozen
  obtain ⟨renew, ids', bytes, zero, zero', N, hs', cs', es, eq, coins', holds', fresh₃, fresh₄,
    far₃, away₃⟩ := out
  obtain ⟨-, farL, -⟩ := renew _ fresh₃
  obtain ⟨-, farK, -⟩ := renew N fun s mem => (fresh₄ s mem).more fun _ mem => nomatch mem
  have later : Extends (S.keep m' [(r 1, 36 * room)])
      ((S.keep m' [(r 1, 36 * room)]).keep heap N) := extends_keep fun x own =>
        own.elim (fun own => (still x own).trans (grow.same x own).symm) fun ⟨s, mem, hit⟩ =>
          (bytes s (List.mem_append_right _ mem) x hit).trans
            (array.same inner stores s mem x hit).symm
  have keep : (S.keep m' [(r 1, 36 * room)]).keep heap N = S.keep heap ((r 1, 36 * room) :: N) :=
    keep_keep
  rw [keep] at coins' holds' later
  refine next q g heap top saved forward was now still spares ⟨zero, zero', (r 1, 36 * room) :: N,
    hs' ++ (boxCells bs ++ vs), cs', es, eq, ⟨hs', vs, rfl, coins', later.ids (grow.ids
      (ids.same fun s mem => bytes s (List.mem_append_left _ mem))), fun s mem t two =>
        farL s (List.mem_append_left _ mem) t (List.mem_append_left _ two)⟩, holds',
    fun s mem => ?_, fun s mem => ?_, fun s mem => ?_, fun s mem t two => ?_⟩ frozen
  · have (one : s ∈ hs' ++ cs') : Fresh G.base A.mem heap _ s := (fresh₃ s one).chain (fun o mem =>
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

end BtcLean.Impl.ISA.X86.Chain
