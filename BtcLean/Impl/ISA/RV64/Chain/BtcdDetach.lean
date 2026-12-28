import BtcLean.Impl.ISA.RV64.Chain.BtcdPushBack
import BtcLean.Impl.ISA.RV64.Chain.ReorgPath

/-!
  # The blocks that a reorganization detaches on RV64

  The function getReorganizeNodes walks from the tip of the best chain down to the
  fork. It puts each node at the back of a list.

  Checked claims:
  * `leads_detach`: the list has the nodes from the tip down to the fork.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {i v D L f a : Word} {n k e : Nat} {new X : List (Word × Nat)} {xs vs : List Word}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem leads_detachStep (rt : Runtime G)
    (elem : Constant S btcdRV64ElementTypeBase btcdRV64ElementType)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (fr : ReorgFrame G S u i v D L)
    (walk : ReorgWalk G S A u i v D L f new (e + G.fee) X D xs vs r m)
    (at_ : r 10 = a) (some : a ≠ 0#64) (other : a ≠ f)
    (own : Within S.I (a, 8)) (shown : Shown G.p.readable 8 (a, 8)) :
    Leads G.p G.lib ⟨0x2ded54#64, r, m⟩ fun t => t.pc = 0x2ded54#64 ∧
      (∀ s ∈ X, Same s m t.mem) ∧ Same (L, 48) m t.mem ∧ t.regs 10 = readLE S.start a 8 ∧
        ∃ x, ReorgWalk G S A u i v D L f new e X D (xs ++ [x]) (vs ++ [a]) t.regs t.mem := by
  obtain ⟨⟨now, top, thread, set, slots⟩, pool, list, far, owned, fresh⟩ := id walk
  obtain ⟨back, detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, thread', site, frame, spill, detach', attach', away, away₁, away₂, away₅, away₃,
    away₄, some₁, some₂⟩ := id fr
  have still := now.world.still
  delta reorgHolds reorgWrites at now pool
  go_run
  rw [ite_eq_right some]
  go_run
  rw [ite_eq_right other]
  go_run 594
  refine leads_name (fun mid => (Linked G.p BtcdBestRV64.image mid ∧
    Linked G.p BtcdJumpsRV64.image mid) ∧ readLE mid (u 2 + 18446744073709551568#64) 8 = a ∧
    ReorgSlots u i v D L f mid ∧ Same (L, 48) m mid ∧ Same (D, 48) m mid ∧
    Same (i + 56#64, 8) m mid ∧ Changes (reorgWrites u i v D L) m mid)
    ⟨⟨code, jumps⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    fun mid ⟨⟨code, jumps⟩, now_, slots, empty, object, index, writes⟩ => ?_
  · simp only [readMemory]
  · exact slots.same (by region) (by region) (by region) (slots.free.same (by region))
      (by simp only [readMemory])
  · region
  · region
  · region
  · delta reorgWrites
    region
  have inner : Covered (reorgWrites u i v D L) (reorgHolds u i v D L) := fun s mem =>
    ⟨s, .tail _ mem, .refl⟩
  have same := pool.same inner writes
  have walk := walk.keep (now.stores writes) (pool.stores now.able writes) same object index slots
    top thread
  refine leads_then (out := fun q final => ∃ x,
    ReorgWalk G S A u i v D L f new e X D (xs ++ [x]) (vs ++ [a]) q final ∧ q 5 = a ∧
      (∀ s ∈ X, Same s mid final) ∧ Same (L, 48) mid final) (leads_pushBack rt elem code jumps fr
        { walk with state := { walk.state with top := ?_, thread := ?_ } } now_)
    fun q heap ⟨x, walk, at_, old, empty'⟩ frozen => ?_
  · simp only [↓readPut]
  · simp only [↓readPut]
  rv_transport frozen
  have still := walk.state.now.world.still
  go_run 580
  refine .done ⟨rfl, same_all (fun s mem => same s (List.mem_append_left _ mem)) old,
    same_trans empty empty', ?_, x, { walk with state := { walk.state with
      top := ?_, thread := ?_ } }⟩
  · simp only [↓readPut]
  · simp only [↓readPut, walk.state.top]
  · simp only [↓readPut, walk.state.thread]

/-- The rest of the loop. The first `k` nodes are in the list, and the other `d`
nodes follow. -/
theorem leads_detach (rt : Runtime G)
    (elem : Constant S btcdRV64ElementTypeBase btcdRV64ElementType)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (fr : ReorgFrame G S u i v D L) (path : Above G S a f n) (d : Nat) (sum : k + d = n)
    (walk : ReorgWalk G S A u i v D L f new (e + d * G.fee) X D xs (descend S a k) r m)
    (at_ : r 10 = back S a k) :
    Leads G.p G.lib ⟨0x2ded54#64, r, m⟩ fun t => t.pc = 0x2dee62#64 ∧
      (∀ s ∈ X, Same s m t.mem) ∧ Same (L, 48) m t.mem ∧
        ∃ ys, ReorgWalk G S A u i v D L f new e X D ys (descend S a n) t.regs t.mem := by
  induction d generalizing k xs r m with
  | zero =>
    obtain rfl : k = n := sum
    rw [Nat.zero_mul, Nat.add_zero] at walk
    rw [path.last] at at_
    have still := walk.state.now.world.still
    have top := walk.state.top
    have forks := walk.state.slots.fork
    have shown := fr.frame
    go_run
    rw [ite_eq_right path.real]
    go_run 850
    refine .done ⟨rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, xs,
      { walk with state := { walk.state with top := ?_, thread := ?_ } }⟩
    · simp only [↓readPut]
    · simp only [↓readPut, walk.state.thread]
  | succ d ih =>
    have lt : k < n := by omega
    refine ((leads_detachStep rt elem code jumps fr (e := e + d * G.fee)
      (walk.cheaper (by rw [Nat.succ_mul]; omega)) at_ (path.some k lt) (path.other k lt)
      (path.own k lt) (path.shown k lt)).frozen G.keep).bind fun t both => ?_
    obtain ⟨_, q, heap⟩ := t
    obtain ⟨⟨rfl, old, empty, at_, x, walk⟩, frozen⟩ := both
    change Frozen G.p m heap at frozen
    rv_transport frozen
    rw [← descend_succ] at walk
    refine (ih (r := q) (m := heap) code jumps (by omega) walk
      (at_.trans (back_next a k))).bind fun t ⟨pc, old', empty', out⟩ =>
        .done ⟨pc, same_all old old', same_trans empty empty', out⟩

end BtcLean.Impl.ISA.RV64.Chain
