import BtcLean.Impl.ISA.BlockImages.BtcdBestAMD64
import BtcLean.Impl.ISA.X86.Chain.BtcdViewNow
import BtcLean.Impl.ISA.X86.Chain.ReorgRenew

/-!
  # The fork and the tip in btcd's getReorganizeNodes on x86-64

  Checked claims:
  * `leads_nodesFork`: the function finds the last common node.
  * `leads_nodesTip`: the function loads the last node of the view.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go
  (Activation ChainAt Given Lasting ViewIn back elements same_all same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {g : Flags} {fs : Word}
  {i v D L f p t : Word} {new X : List (Word × Nat)} {e cap : Nat} {xs vs : List Word}
  {a l : List BlockHeader}

set_option maxRecDepth 65536 in
/-- The function finds the last common node of both chains. The run goes to the
first loop. -/
theorem leads_nodesFork (code : Linked G.p BtcdBestAMD64.image m)
    (views : Linked G.p BtcdViewAMD64.image m) (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L xs vs r m)
    (spots : ∀ s ∈ [(v + 8#64, 24), (p, 8 * cap)], s ∈ X ∧ Lasting G.base m s)
    (array : Owned (reads G.p) (writes G.p) 8 (p, 8 * cap)) (view : ViewIn G.base S m v p t cap l)
    (chain : ChainAt G.base S (u 3) a) :
    Leads G.p G.lib ⟨0x7a46dd#64, r, g, m, fs⟩ fun q => q.fsBase = fs ∧
      ∃ c, ForkAt S (u 3) a t l c ∧ q.pc = 0x7a4740#64 ∧ q.regs 1 = u 3 ∧
        q.regs 0 = back S (u 3) (a.length - c) ∧
        ReorgWalk G S A u i v D L (back S (u 3) (a.length - c)) new e X L xs vs q.regs q.mem ∧
          (∀ s ∈ X, Same s m q.mem) ∧ Same (D, 48) m q.mem := by
  obtain ⟨⟨now, mid, set, slots⟩, pool, list', far, owned, fresh⟩ := id walk
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id mid
  simp only [subLiteral] at top base saved
  obtain ⟨detach, attach, forks, chain', node, free, free'⟩ := id slots
  obtain ⟨link, high, shown, thread', low', high', below, site, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  have still := now.world.still
  have skirts := now.skirts
  have last : ∀ s ∈ [(v + 8#64, 24), (p, 8 * cap)], Lasting G.base m s := fun s one =>
    (spots s one).2
  delta reorgHolds reorgWrites at now pool
  have part := pool.sub (ks := [(v + 8#64, 24), (p, 8 * cap)]) fun s one =>
    List.mem_append_left _ (spots s one).1
  xgo_run
  refine leads_keep now pool (leads_forkNow (p := p) (cap := cap) (t := t) (l := l) (a := a) ?_
    (ready_pool (qs := []) now part ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_30 =>
    xgo_next q heap ⟨pool, bytes, ⟨c, fork, at_⟩, free'⟩
    have lock : LockAt heap (i + 24#64) 0#64 0#64 0#64 := free.same (by region)
    generalize eq : RV64.Go.back S (u 3) (a.length - c) = f' at at_
    xgo_run 256
    refine leads_name (fun final => ReorgSlots u i v D L f' final ∧ Same (D, 48) m final ∧
      Same (L, 48) m final ∧ Same (i + 56#64, 8) m final ∧
      readLE final (u 4 + 18446744073709551608#64) 8 = u 5 ∧
      Changes [(u 4 + 18446744073709551520#64, 96)] heap final) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_, ?_⟩ fun final ⟨slots, empty, object, index, saved, wrote⟩ => ?_
    on_goal -1 =>
      have wrote' : Changes (reorgWrites u i v D L) heap final := wrote.mono (by simp)
      have pool' := pool.stores now.able wrote'
      have old := same_all bytes (pool.same (by region) wrote')
      rw [← eq] at slots
      refine .done ⟨rfl, c, fork, rfl, ?_, ?_, ⟨⟨now.stores wrote', ?_, same_trans set index,
        slots⟩, pool', list'.same object fun s mem => old s (List.mem_append_right _ mem), far,
        owned, fun s mem => (fresh s mem).last (pool'.held s (List.mem_append_right _ mem))⟩,
        fun s mem => old s (List.mem_append_left _ mem), empty⟩
      · simp only [↓readPut]
      · simp only [↓readPut, eq]
      · xgo_midway
    case refine_6 => exact lock.same (by region)
    all_goals first | simp only [readMemory] | region
  case refine_21 =>
    have wrote : Changes [(u 4 + 18446744073709551520#64, 96)] m (Btcd.RiscV.storeLE 8 m
        (u 4 + 18446744073709551520#64) 8013555#64) := by region
    have call := part.same (by region) wrote
    exact view.same (call _ (.head _)) (call _ (.tail _ (.head _)))
  case refine_22 =>
    have wrote : Changes [(u 4 + 18446744073709551520#64, 96)] m (Btcd.RiscV.storeLE 8 m
        (u 4 + 18446744073709551520#64) 8013555#64) := by region
    exact fun s one => (last s one).grown fun x live => by
      rwa [RV64.Go.live_same (List.forall_mem_singleton.mpr
        (now.able _ (.head _))) wrote]
  all_goals xgo_side

set_option maxRecDepth 65536 in
/-- The function loads the last node of the view. The run goes to the last loop,
which fills the list at `D`. -/
theorem leads_nodesTip (code : Linked G.p BtcdBestAMD64.image m)
    (views : Linked G.p BtcdViewAMD64.image m) (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L xs vs r m) (none : ListAt m D [] [])
    (spots : ∀ s ∈ [(v + 8#64, 24), (p, 8 * cap)], s ∈ X ∧ Lasting G.base m s)
    (array : Owned (reads G.p) (writes G.p) 8 (p, 8 * cap)) (view : ViewIn G.base S m v p t cap l) :
    Leads G.p G.lib ⟨0x7a489a#64, r, g, m, fs⟩ fun q => q.fsBase = fs ∧ q.pc = 0x7a48c0#64 ∧
      q.regs 0 = t ∧
      ReorgWalk G S A u i v D L f new e (X ++ elements xs) D [] [] q.regs q.mem ∧
        ListAt q.mem L xs vs ∧ ∀ s ∈ X ++ elements xs, Same s m q.mem := by
  obtain ⟨⟨now, mid, set, slots⟩, pool, list', far, owned, fresh⟩ := id walk
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id mid
  simp only [subLiteral] at top base saved
  obtain ⟨detach, attach, forks, chain', node, free, free'⟩ := id slots
  obtain ⟨link, high, shown, thread', low', high', below, site, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have siteShown : Shown (reads G.p) _ _ := siteShown
  have object : Owned (reads G.p) (writes G.p) _ _ := object
  have object' : Owned (reads G.p) (writes G.p) _ _ := object'
  have still := now.world.still
  have skirts := now.skirts
  have last : ∀ s ∈ [(v + 8#64, 24), (p, 8 * cap)], Lasting G.base m s := fun s one =>
    (spots s one).2
  delta reorgHolds reorgWrites at now pool
  have part := pool.sub (ks := [(v + 8#64, 24), (p, 8 * cap)]) fun s one =>
    List.mem_append_left _ (spots s one).1
  xgo_run
  refine leads_keep now pool (leads_tipNow (p := p) (cap := cap) (t := t) (l := l) ?_
    (ready_pool (qs := []) now part ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_29 =>
    xgo_next q heap ⟨pool, bytes, at_, free'⟩
    have lock : LockAt heap (i + 24#64) 0#64 0#64 0#64 := free.same (by region)
    have empty : Same (D, 48) m heap := by region
    have object : Same (L, 48) m heap := by region
    have index : Same (i + 56#64, 8) m heap := by region
    have slots := slots.same (heap := heap) (by region) (by region) lock free'
    xgo_run 640
    refine .done ⟨rfl, rfl, ?_, ⟨⟨now, ?_, same_trans set index, slots⟩, ?_,
      none.same empty fun _ mem => (nomatch mem), fun _ mem => (nomatch mem),
      fun _ mem => (nomatch mem), fun _ mem => (nomatch mem)⟩,
      list'.same object fun s mem => bytes s (List.mem_append_right _ mem), bytes⟩
    · exact at_
    · xgo_midway
    · rw [show X ++ elements xs ++ elements [] = X ++ elements xs from List.append_nil _]
      exact pool
  case refine_21 =>
    have wrote : Changes [(u 4 + 18446744073709551520#64, 96)] m (Btcd.RiscV.storeLE 8 m
        (u 4 + 18446744073709551520#64) 8013995#64) := by region
    have call := part.same (by region) wrote
    exact view.same (call _ (.head _)) (call _ (.tail _ (.head _)))
  case refine_22 =>
    have wrote : Changes [(u 4 + 18446744073709551520#64, 96)] m (Btcd.RiscV.storeLE 8 m
        (u 4 + 18446744073709551520#64) 8013995#64) := by region
    exact fun s one => (last s one).grown fun x live => by
      rwa [RV64.Go.live_same (List.forall_mem_singleton.mpr
        (now.able _ (.head _))) wrote]
  all_goals xgo_side

end BtcLean.Impl.ISA.X86.Chain
