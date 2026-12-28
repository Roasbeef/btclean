import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewNow
import BtcLean.Impl.ISA.RV64.Chain.ReorgRenew

/-!
  # The fork and the tip in btcd's getReorganizeNodes

  Checked claims:
  * `leads_nodesFork`: the function finds the last common node.
  * `leads_nodesTip`: the function loads the last node of the view.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {i v D L f p t : Word} {new X : List (Word × Nat)} {e cap : Nat} {xs vs : List Word}
  {a l : List BlockHeader}

set_option maxRecDepth 65536 in
/-- The function finds the last common node of both chains. The run goes to the
first loop. -/
theorem leads_nodesFork (code : Linked G.p BtcdBestRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (fr : ReorgFrame G S u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L xs vs r m)
    (spots : ∀ s ∈ [(v + 8#64, 24), (p, 8 * cap)], s ∈ X ∧ Lasting G m s)
    (array : Owned G.p.readable G.p.writable 8 (p, 8 * cap)) (view : ViewIn G S m v p t cap l)
    (chain : ChainAt G S (u 11) a) :
    Leads G.p G.lib ⟨0x2deba6#64, r, m⟩ fun q =>
      ∃ c, ForkAt S (u 11) a t l c ∧ q.pc = 0x2debee#64 ∧ q.regs 5 = u 11 ∧
        q.regs 10 = back S (u 11) (a.length - c) ∧
        ReorgWalk G S A u i v D L (back S (u 11) (a.length - c)) new e X L xs vs q.regs q.mem ∧
          (∀ s ∈ X, Same s m q.mem) ∧ Same (D, 48) m q.mem := by
  obtain ⟨⟨now, top, thread, set, slots⟩, pool, list', far, owned, fresh⟩ := id walk
  obtain ⟨back, detach, attach, forks, chain', node, free, free'⟩ := id slots
  obtain ⟨link, thread', site, frame, spill, detach', attach', away, away₁, away₂, away₅, away₃,
    away₄, some₁, some₂⟩ := id fr
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have still := now.world.still
  have skirts := now.skirts
  have last : ∀ s ∈ [(v + 8#64, 24), (p, 8 * cap)], Lasting G m s := fun s one => (spots s one).2
  delta reorgHolds reorgWrites at now pool
  have part := pool.sub (ks := [(v + 8#64, 24), (p, 8 * cap)]) fun s one =>
    List.mem_append_left _ (spots s one).1
  go_run
  refine leads_keep now pool (leads_forkNow (p := p) (cap := cap) (t := t) (l := l) (a := a) ?_
    (now.ready_pool (qs := []) part ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_
  case refine_26 =>
    go_next q heap ⟨pool, bytes, ⟨c, fork, at_⟩, free'⟩
    have lock : LockAt heap (i + 24#64) 0#64 0#64 0#64 := free.same (by region)
    generalize eq : Go.back S (u 11) (a.length - c) = f' at at_
    go_run 222
    refine leads_name (fun final => ReorgSlots u i v D L f' final ∧ Same (D, 48) m final ∧
      Same (L, 48) m final ∧ Same (i + 56#64, 8) m final ∧
      Changes [(u 2 + 18446744073709551528#64, 88)] heap final) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_⟩ fun final ⟨slots, empty, object, index, writes⟩ => ?_
    on_goal -1 =>
      have writes' : Changes (reorgWrites u i v D L) heap final := writes.mono (by simp)
      have pool' := pool.stores now.able writes'
      have old := same_all bytes (pool.same (by region) writes')
      rw [← eq] at slots
      refine .done ⟨c, fork, rfl, ?_, ?_, ⟨⟨now.stores writes', ?_, ?_, same_trans set index,
        slots⟩, pool', list'.same object fun s mem => old s (List.mem_append_right _ mem), far,
        owned, fun s mem => (fresh s mem).last (pool'.held s (List.mem_append_right _ mem))⟩,
        fun s mem => old s (List.mem_append_left _ mem), empty⟩
      · simp only [↓readPut]
      · simp only [↓readPut, eq]
      · simp only [↓readPut]
      · simp only [↓readPut]
    case refine_7 => exact lock.same (by region)
    all_goals first | simp only [readMemory] | region
  all_goals go_side

set_option maxRecDepth 65536 in
/-- The function loads the last node of the view. The run goes to the last loop,
which fills the list at `D`. -/
theorem leads_nodesTip (code : Linked G.p BtcdBestRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (fr : ReorgFrame G S u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L xs vs r m) (none : ListAt m D [] [])
    (spots : ∀ s ∈ [(v + 8#64, 24), (p, 8 * cap)], s ∈ X ∧ Lasting G m s)
    (array : Owned G.p.readable G.p.writable 8 (p, 8 * cap)) (view : ViewIn G S m v p t cap l) :
    Leads G.p G.lib ⟨0x2ded30#64, r, m⟩ fun q => q.pc = 0x2ded54#64 ∧ q.regs 10 = t ∧
      ReorgWalk G S A u i v D L f new e (X ++ elements xs) D [] [] q.regs q.mem ∧
        ListAt q.mem L xs vs ∧ ∀ s ∈ X ++ elements xs, Same s m q.mem := by
  obtain ⟨⟨now, top, thread, set, slots⟩, pool, list', far, owned, fresh⟩ := id walk
  obtain ⟨back, detach, attach, forks, chain', node, free, free'⟩ := id slots
  obtain ⟨link, thread', site, frame, spill, detach', attach', away, away₁, away₂, away₅, away₃,
    away₄, some₁, some₂⟩ := id fr
  obtain ⟨siteShown, siteOwn, siteIndex, siteView, object, object'⟩ := site
  have still := now.world.still
  have skirts := now.skirts
  have last : ∀ s ∈ [(v + 8#64, 24), (p, 8 * cap)], Lasting G m s := fun s one => (spots s one).2
  delta reorgHolds reorgWrites at now pool
  have part := pool.sub (ks := [(v + 8#64, 24), (p, 8 * cap)]) fun s one =>
    List.mem_append_left _ (spots s one).1
  go_run
  refine leads_keep now pool (leads_tipNow (p := p) (cap := cap) (t := t) (l := l) ?_
    (now.ready_pool (qs := []) part ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_
  case refine_25 =>
    go_next q heap ⟨pool, bytes, at_, free'⟩
    have lock : LockAt heap (i + 24#64) 0#64 0#64 0#64 := free.same (by region)
    have empty : Same (D, 48) m heap := by region
    have object : Same (L, 48) m heap := by region
    have index : Same (i + 56#64, 8) m heap := by region
    have slots := slots.same (heap := heap) (by region) (by region) (by region) lock free'
    go_run 580
    refine .done ⟨rfl, ?_, ⟨⟨now, ?_, ?_, same_trans set index, slots⟩, ?_,
      none.same empty fun _ mem => (nomatch mem), fun _ mem => (nomatch mem),
      fun _ mem => (nomatch mem), fun _ mem => (nomatch mem)⟩,
      list'.same object fun s mem => bytes s (List.mem_append_right _ mem), bytes⟩
    · exact at_
    · assumption
    · assumption
    · rw [show X ++ elements xs ++ elements [] = X ++ elements xs from List.append_nil _]
      exact pool
  all_goals go_side

end BtcLean.Impl.ISA.RV64.Chain
