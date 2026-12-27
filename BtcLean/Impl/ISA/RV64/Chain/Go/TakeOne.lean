import BtcLean.Impl.ISA.RV64.Chain.Go.Commit
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # One range of a pool for the function itself

  A function reads or writes one range of a pool. For this stretch the range is one of
  its own ranges, and the pool has the others.

  Checked claims:
  * `Now.pick`: the state with one range out of the pool.
  * `Now.unpick`: the range is back in the pool.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {A : Activation} {sp : Word} {depth k : Nat}
  {w l new hs ks : List (Word × Nat)} {m : Memory} {s : Word × Nat}

/-- The range `s` leaves the pool. -/
theorem Now.pick (now : Now G S A sp depth w l new k m) (pool : Pool G S A sp l hs m)
    (mem : s ∈ hs) (sub : ∀ t ∈ ks, t ∈ hs) (apart : Away s ks) :
    Now G S A sp depth (s :: w) (s :: l) new k m ∧ Pool G S A sp (s :: l) ks m ∧ Away s l :=
  ⟨{ now with
      able := List.forall_mem_cons.mpr ⟨pool.able s mem, now.able⟩
      held := List.forall_mem_cons.mpr ⟨pool.held s mem, now.held⟩
      mine := List.forall_mem_cons.mpr ⟨pool.mine s mem, now.mine⟩ },
    { pool.sub sub with
      away := fun t one => List.forall_mem_cons.mpr
        ⟨(apart t one).symm, pool.away t (sub t one)⟩ },
    pool.away s mem⟩

/-- The range `s` joins the pool again. -/
theorem Now.unpick (now : Now G S A sp depth (s :: w) (s :: l) new k m)
    (pool : Pool G S A sp (s :: l) hs m) (away : Away s l) :
    Now G S A sp depth w l new k m ∧ Pool G S A sp l (s :: hs) m :=
  ⟨{ now with
      able := fun t mem => now.able t (.tail _ mem)
      held := fun t mem => now.held t (.tail _ mem)
      mine := fun t mem => now.mine t (.tail _ mem) },
    { able := List.forall_mem_cons.mpr ⟨now.able _ (.head _), pool.able⟩
      held := List.forall_mem_cons.mpr ⟨now.held _ (.head _), pool.held⟩
      mine := List.forall_mem_cons.mpr ⟨now.mine _ (.head _), pool.mine⟩
      away := List.forall_mem_cons.mpr
        ⟨away, fun t mem q one => pool.away t mem q (.tail _ one)⟩ }⟩

end BtcLean.Impl.ISA.RV64.Go
