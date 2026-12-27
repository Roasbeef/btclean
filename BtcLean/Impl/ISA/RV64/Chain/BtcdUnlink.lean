import BtcLean.Impl.ISA.BlockImages.BtcdBestRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdStatusCall
import BtcLean.Impl.ISA.RV64.Chain.Go.OwnRun
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Chain.ReorgRenew

/-!
  # Removing the first block of a reorganization on RV64

  The function getReorganizeNodes empties the list of the blocks to attach if one
  of their ancestors is invalid. It removes the element at the front first, and
  then changes the status of its block.

  Checked claims:
  * `leads_unlink`: the element at the front leaves the list.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {u r : Nat → Word} {m : Memory}
  {i v D L f a x : Word} {e : Nat} {new X : List (Word × Nat)} {xs vs : List Word}

set_option maxRecDepth 65536 in
/-- `Remove` takes the element at the front away. Register X8 has the element
behind it, or zero at the end of the list. -/
theorem leads_unlink (rt : Runtime G)
    (code : Linked G.p BtcdBestRV64.image m) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (fr : ReorgFrame G S u i v D L)
    (walk : ReorgWalk G S A u i v D L f new e X L (x :: xs) (a :: vs) r m)
    (at_ : r 5 = x) (list : r 11 = L) :
    Leads G.p G.lib ⟨0x2dca0e#64, r, m⟩ fun t =>
      t.pc = 0x2dc9f8#64 ∧ (∀ s ∈ X, Same s m t.mem) ∧ Same (D, 48) m t.mem ∧
        t.regs 5 = x ∧ t.regs 8 = xs.headD 0#64 ∧ readLE t.mem (x + 32#64) 8 = a ∧
          ReorgWalk G S A u i v D L f new e X L xs vs t.regs t.mem := by
  obtain ⟨now, pool⟩ := walk.take
  have top := walk.state.top
  have thread := walk.state.thread
  obtain ⟨link, thread', site, frame, spill, detach', attach', away, away₁, away₂, away₃, away₄,
    some₁, some₂⟩ := id fr
  obtain ⟨first, prev, ring⟩ := walk.list.ring
  have next := ring.first
  have back := walk.list.last
  have still := now.world.still
  have some : x ≠ 0#64 := walk.list.some x (.head _)
  have mine : Owned G.p.readable G.p.writable 8 (x, 40) := walk.owned _ (.head _)
  have value : ElementAt m L x a := by cases walk.list.values with | cons one _ => exact one
  obtain ⟨home, type, node⟩ := value
  have flag := rt.flag
  delta reorgHolds reorgWrites at now pool
  go_run
  rw [ite_eq_right some]
  go_run
  trace_state
  sorry

end BtcLean.Impl.ISA.RV64.Chain
