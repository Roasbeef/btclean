import BtcLean.Impl.ISA.RV64.Chain.Go.Stretch
import BtcLean.Impl.ISA.RV64.Chain.HoldRun

/-!
  # A part of a function that does not touch the best chain

  A log line is a part of a function. It allocates its arguments, and it only writes
  some local variables. A theorem about such a part does not need to know the best chain.

  Checked claims:
  * `HoldRun.stretch`: the function goes on behind such a part.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f n rs ls : List (Word × Nat)} {s : BestStore} {t pc at_ : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {m : Memory}
  {post : State → Prop} {out : (Nat → Word) → Memory → Prop} {x : State}

/-- The state behind a part that writes the ranges `rs`. -/
theorem HoldRun.behind (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (back : Reached G at_ H.sp m rs k out x) (sub : Covered rs f) (cheap : k ≤ e) :
    HoldRun G V C S H f n s t l W c depth (e - k) x.regs x.mem ∧ Spares f rs m x.mem := by
  have wide : Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have wide' : Covered rs (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, one, part⟩ := wide r mem
    exact ⟨u, List.mem_append_left _ one, part⟩
  obtain ⟨one, two, three, far⟩ := run.fixed sub
  obtain ⟨now, pool, spares, bytes, -⟩ := run.now.behind run.pool back wide wide' cheap
  have same {r : Word × Nat} (mem : r ∈ holdRanges H.i H.v f ++ H.kept) (away : Away r rs) :
      Same r m x.mem := fun y hit => spares r mem y hit
    (outside_iff.mpr fun u one other => away u one y hit other)
  have third : Same (H.v, 32) m x.mem :=
    same (List.mem_append_left _ (.tail _ (.tail _ (.head _)))) three
  have part : Part (H.v + 8#64, 24) (H.v, 32) := by region
  exact ⟨⟨run.toHoldState.next lib now pool run.apart run.clear
    (fun r mem => same (List.mem_append_right _ mem) (far r mem)) bytes
    (run.index.lock.same (same (.head _) one)) (same (.tail _ (.head _)) two)
    (fun y hit => third y (part y hit)) ((third.read (by region)).trans run.index.free) back.top
    back.thread, coins.same run.coins fun r mem => bytes r (BestStore.coins_sub mem)⟩,
    fun r mem y hit off => spares r (List.mem_append_left _ (.tail _ (.tail _ (.tail _ mem)))) y hit
      off⟩

/-- The function goes on behind a part that writes the ranges `rs`. -/
theorem HoldRun.stretch (run : HoldRun G V C S H f n s t l W c depth e q m)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (sub : Covered rs f)
    (use : Covered ls f) (cheap : k ≤ e)
    (part : Now G S ⟨H.sp, rs, k, m⟩ H.sp depth rs ls [] k m →
      Leads G.p G.lib ⟨pc, q, m⟩ (Reached G at_ H.sp m rs k out))
    (next : ∀ q heap, out q heap →
      HoldRun G V C S H f n s t l W c depth (e - k) q heap → Spares f rs m heap →
      Frozen G.p m heap → Leads G.p G.lib ⟨at_, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, q, m⟩ post := by
  have own {rs : List (Word × Nat)} (sub : Covered rs f) :
      Covered rs (holdRanges H.i H.v f) := fun r mem => by
    obtain ⟨u, one, part⟩ := sub r mem
    exact ⟨u, .tail _ (.tail _ (.tail _ one)), part⟩
  have use' : Covered ls (holdRanges H.i H.v f ++ H.kept) := fun r mem => by
    obtain ⟨u, one, part⟩ := own use r mem
    exact ⟨u, List.mem_append_left _ one, part⟩
  refine ((part (run.now.inner (own sub) use' cheap)).frozen G.keep).bind
    fun ⟨pc', q', heap⟩ ⟨back, frozen⟩ => ?_
  obtain ⟨run, spares⟩ := run.behind lib coins back sub cheap
  obtain rfl : pc' = at_ := back.at_
  exact next q' heap back.out run spares frozen

end BtcLean.Impl.ISA.RV64.Chain
