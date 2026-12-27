import BtcLean.Impl.ISA.RV64.Chain.ReorgPath
import BtcLean.Impl.ISA.X86.Chain.BtcdPushBack

/-!
  # The blocks that a reorganization detaches on x86-64

  The function getReorganizeNodes walks from the tip of the best chain down to the
  fork. It puts each node at the back of a list.

  Checked claims:
  * `leads_detach`: the list has the nodes from the tip down to the fork.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Constant Given back back_next same_all same_trans)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {g : Flags} {fs : Word}
  {i v D L f a : Word} {n k e : Nat} {new X : List (Word × Nat)} {xs vs : List Word}

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
theorem leads_detachStep (rt : Runtime G)
    (elem : Constant S btcdAMD64ElementTypeBase btcdAMD64ElementType)
    (code : Linked G.p BtcdBestAMD64.image m)
    (fr : ReorgFrame G S A u i v D L)
    (walk : ReorgWalk G S A u i v D L f new (e + G.fee) X D xs vs r m)
    (at_ : r 0 = a) (some : a ≠ 0#64) (other : a ≠ f)
    (own : Within S.I (a, 8)) (shown : Shown (reads G.p) 8 (a, 8)) :
    Leads G.p G.lib ⟨0x7a48c0#64, r, g, m, fs⟩ fun t => t.fsBase = fs ∧ t.pc = 0x7a48c0#64 ∧
      (∀ s ∈ X, Same s m t.mem) ∧ Same (L, 48) m t.mem ∧ t.regs 0 = readLE S.start a 8 ∧
        ∃ x, ReorgWalk G S A u i v D L f new e X D (xs ++ [x]) (vs ++ [a]) t.regs t.mem := by
  obtain ⟨⟨now, mid, set, slots⟩, pool, list, far, owned, fresh⟩ := id walk
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id mid
  simp only [subLiteral] at top base saved
  obtain ⟨detach, attach, forks, chain, node, free, free'⟩ := id slots
  obtain ⟨link, high, shown, thread', low', high', below, site, frame, spill, detach', attach',
    away, away₀, away₁, away₂, away₅, away₃, away₄, some₁, some₂⟩ := id fr
  have still := now.world.still
  delta reorgHolds reorgWrites at now pool
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  rw [ite_eq_right other.symm]
  xgo_run 668
  refine leads_name (fun mid => Linked G.p BtcdBestAMD64.image mid ∧
    readLE mid (u 4 + 18446744073709551560#64) 8 = a ∧
    ReorgSlots u i v D L f mid ∧ Same (L, 48) m mid ∧ Same (D, 48) m mid ∧
    Same (i + 56#64, 8) m mid ∧ readLE mid (u 4 + 18446744073709551608#64) 8 = u 5 ∧
    Changes (reorgWrites u i v D L) m mid)
    ⟨code, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    fun mid ⟨code, now_, slots, empty, object, index, saved, wrote⟩ => ?_
  · simp only [readMemory]
  · exact slots.same (by region) (by region) (slots.free.same (by region))
      (by simp only [readMemory])
  · region
  · region
  · region
  · simp only [readMemory]
  · delta reorgWrites
    region
  have inner : Covered (reorgWrites u i v D L) (reorgHolds u i v D L) := fun s mem =>
    ⟨s, .tail _ (.tail _ mem), .refl⟩
  have same := pool.same inner wrote
  have mid' : Midway G 88 u A.mem (put r 1 f) mid := by xgo_midway
  have walk := walk.keep (now.stores wrote) (pool.stores now.able wrote) same object index slots
    mid'
  refine leads_then (out := fun q final => ∃ x,
    ReorgWalk G S A u i v D L f new e X D (xs ++ [x]) (vs ++ [a]) q final ∧ q 1 = a ∧
      (∀ s ∈ X, Same s mid final) ∧ Same (L, 48) mid final) (leads_pushBack rt elem code fr
        walk now_)
    fun q g heap ⟨x, walk, at_, old, empty'⟩ frozen => ?_
  x_transport frozen
  have still := walk.state.now.world.still
  obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id walk.state.mid
  simp only [subLiteral] at top base saved
  xgo_run 640
  refine .done ⟨rfl, rfl, same_all (fun s mem => same s (List.mem_append_left _ mem)) old,
    same_trans empty empty', ?_, x, { walk with state := { walk.state with
      mid := ?_ } }⟩
  · simp only [↓readPut]
  · xgo_midway

/-- The rest of the loop. The first `k` nodes are in the list, and the other `d`
nodes follow. -/
theorem leads_detach (rt : Runtime G)
    (elem : Constant S btcdAMD64ElementTypeBase btcdAMD64ElementType)
    (code : Linked G.p BtcdBestAMD64.image m)
    (fr : ReorgFrame G S A u i v D L) (path : Above G.base S a f n) (d : Nat) (sum : k + d = n)
    (walk : ReorgWalk G S A u i v D L f new (e + d * G.fee) X D xs (descend S a k) r m)
    (at_ : r 0 = back S a k) :
    Leads G.p G.lib ⟨0x7a48c0#64, r, g, m, fs⟩ fun t => t.fsBase = fs ∧ t.pc = 0x7a49de#64 ∧
      (∀ s ∈ X, Same s m t.mem) ∧ Same (L, 48) m t.mem ∧
        ∃ ys, ReorgWalk G S A u i v D L f new e X D ys (descend S a n) t.regs t.mem := by
  induction d generalizing k xs r g m with
  | zero =>
    obtain rfl : k = n := sum
    rw [Nat.zero_mul, Nat.add_zero] at walk
    rw [path.last] at at_
    have still := walk.state.now.world.still
    obtain ⟨top, base, thread, low_zero, high_zero, forward, link', saved⟩ := id walk.state.mid
    simp only [subLiteral] at top base saved
    have forks := walk.state.slots.fork
    have shown := fr.frame
    xgo_run
    rw [ite_eq_right path.real]
    xgo_run 926
    refine .done ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, xs,
      { walk with state := { walk.state with mid := ?_ } }⟩
    · xgo_midway
  | succ d ih =>
    have lt : k < n := by omega
    refine ((leads_detachStep rt elem code fr (e := e + d * G.fee)
      (walk.cheaper (by rw [Nat.succ_mul]; omega)) at_ (path.some k lt) (path.other k lt)
      (path.own k lt) (path.shown k lt)).frozen G.keep).bind fun t both => ?_
    obtain ⟨_, q, g', heap, seg⟩ := t
    obtain ⟨⟨rfl, rfl, old, empty, at_, x, walk⟩, frozen⟩ := both
    change Frozen (user G.p) m heap at frozen
    x_transport frozen
    rw [← descend_succ] at walk
    refine (ih (r := q) (m := heap) code (by omega) walk
      (at_.trans (back_next a k))).bind fun t ⟨tls, pc, old', empty', out⟩ =>
        .done ⟨tls, pc, same_all old old', same_trans empty empty', out⟩

end BtcLean.Impl.ISA.X86.Chain
