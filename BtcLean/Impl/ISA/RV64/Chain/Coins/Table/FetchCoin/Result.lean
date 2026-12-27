import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Look
import BtcLean.Impl.ISA.RV64.Chain.Coins.ViewStep

/-!
# What `FetchCoin` returns

The function returns the address of the entry for the outpoint, or the null address if no view has
a coin for it.

Checked claims:

* `fetchReturn`: the last part of the function restores the registers.
* `fetchFound`: the function returns the entry that it has found.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {k : Nat}
  {cell : Word} {r u : Nat → Word} {m heap : Memory}

/-- The cache at `v` had the shape `s`, and the view below had the ranges `G`. The call has used
the stack `S`. The cache stands for the same set, and `a` is the address of the entry for `o`. -/
def Fetched (p : Permissions) (H : Heap (Data p)) (B : CoinBase p H) (v : Word) (coins : UtxoSet)
    (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint)
    (S : Word × Nat) (m : Memory) (a : Word) (heap : Memory) : Prop :=
  (∃ z G', CacheHolds p H B v coins z w under G' heap ∧
    ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [S] (B.cost + 7) m (z.ranges v ++ G') heap ∧
    (a = 0#64 ∧ coins.lookup o = none ∨ ∃ e ∈ z.entries, e.key = o ∧ a = e.node))

/-- The state after the call. -/
abbrev FetchDone (p : Permissions) (H : Heap (Data p)) (B : CoinBase p H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (o : OutPoint) (k : Nat) (r : Nat → Word) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64FetchCoinBase, r, m⟩ (s.ranges v ++ G ++ [below (r 2) (k + 96)]) fun q out =>
    Fetched p H B v coins s w under G o (below (r 2) (k + 96)) m (q 10) out

/-- The step with all of the stack. -/
theorem FetchSite.widen {F F' : List (Word × Nat)} {R : Memory → Nat → Prop} {c : Nat}
    (site : FetchSite p lib H B v coins s w under G o k cell r m)
    (step : ViewStep p H R F [(r 2 - 4448#64, 4448)] c m F' heap) :
    ViewStep p H R F [below (r 2) (k + 96)] c m F' heap :=
  step.parts (List.forall_mem_singleton.mpr ⟨_, .head _,
    below_head (a := r 2) (j := 4448) (n := k + 96) (by have := site.deep; omega)⟩)

set_option maxRecDepth 65536 in
/-- The last part of the function. -/
theorem fetchReturn (site : FetchSite p lib H B v coins s w under G o k cell r m)
    (held : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r u heap) (u21 : u 21 = cell)
    (done : Fetched p H B v coins s w under G o (below (r 2) (k + 96)) m (u 10) heap) :
    Leads p lib ⟨coreRV64FetchCoinBase + 104#64, u, heap⟩
      (FetchDone p H B v coins s w under G o k r m) := by
  obtain ⟨stack, -, -⟩ := site.near
  have link := site.link
  obtain ⟨setting, u2, kept, saved, sg⟩ := held
  simp only [SavedAt, and_true] at saved
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22⟩ := saved
  obtain ⟨-, -, -, guard, guardFixed, -, -⟩ := id setting.host
  have code' := setting.code .fetchCoin
  rv_run code'
  rv_run code'
  have keeps : H.Keeps (s.ranges v ++ G ++ [below (r 2) (k + 96)]) m heap := by
    obtain ⟨z, G', -, step, -⟩ := done
    exact step.through.keeps
  refine handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) keeps ?_
  rwa [show Btcd.RiscV.put _ _ _ 10 = u 10 by rv_fact]

set_option maxRecDepth 65536 in
/-- The cache has an entry for the outpoint. -/
theorem fetchFound (site : FetchSite p lib H B v coins s w under G o k cell r m)
    (now : FetchOpened p lib H cell v s o r u heap)
    (changes : Changes [(r 2 - 4448#64, 4448)] m heap) {xs ys : List Entry} {e : Entry}
    (order : s.entries = xs ++ e :: ys) (key : e.key = o) (u10 : u 10 = frontOf v xs) :
    Leads p lib ⟨coreRV64FetchCoinBase + 82#64, u, heap⟩
      (FetchDone p H B v coins s w under G o k r m) := by
  obtain ⟨stack, taken, off⟩ := site.near
  have holds := (site.holds.quiet changes taken stack.write off).1
  have cache := holds.cache
  have mem : e ∈ s.entries := order ▸ by simp
  have own := (cache.entries e mem).own
  have link := (cache.next order).1
  obtain ⟨front, -, frontOff⟩ := cache.front order
  have frontAway := frontOff _ fun f mem => off f (List.mem_append_left _ mem)
  obtain ⟨held, u8, u9, u19, u20, u21, u22⟩ := now
  have host := held.setting.host
  have first := host.live (a := frontOf v xs) (by have := front.toShown; region)
  have some := host.live (a := e.node) (by have := own.toShown; region)
  have finish := fun q fin (now : FrameHeld p lib H cell 96 72 fetchSaves fetchSame r q fin) =>
    fetchReturn site now
  have start := fun _ : Unit => held
  have top := held.top
  replace changes := fun _ : Unit => changes
  have code' := held.setting.code .fetchCoin
  rv_run code' 104
  rw [ite_eq_right first]
  rv_run code' 104
  rw [ite_eq_right some]
  rv_run code' 104
  refine leads_pause (known := fun out => Changes [(r 2 - 96#64, 24)] heap out ∧
    readLE out (r 2 - 88#64) 8 = e.node) ?_ ?_
  · refine ⟨?_, ?_⟩ <;> rv_fact
  rintro fin ⟨more, slot⟩
  have all : Changes [(r 2 - 4448#64, 4448)] m fin := by
    have changes := changes ()
    rv_fact
  obtain ⟨holds, step⟩ := site.holds.quiet all taken stack.write off
  have still : Frozen p heap fin := changes_frozen more (by simpa using by region)
  clear code'
  have code' := (held.setting.frozen still).code .fetchCoin
  rv_run code' 104
  refine finish _ fin ((start ()).upper (n := 72) still ?_ ?_ ?_) ?_
    ⟨s, G, holds, site.widen (step.less (fun _ _ => cacheRoom_less) (by omega)),
      .inr ⟨e, mem, key, ?_⟩⟩
  · exact changes_copy more (List.forall_mem_singleton.mpr (by region))
  · rv_fact
  · rv_keeps
  · rv_fact
  · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
