import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.Now
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready

/-!
  # A callee as a part of the run of its caller

  Some functions of btcd work on the same objects as their callers. Then it is easier to
  describe the callee as a part of the run of the caller. It has a frame below the stack
  pointer of the caller.

  Checked claims:
  * `frame_beside`: the frame meets no range that the caller relies on.
  * `Now.inner`: the callee allocates its frame.
  * `Now.outer`: behind the return, the caller goes on with its own stack pointer.
  * `Now.above`: a new object is not on the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

variable {G : Program} {S : Given} {A : Activation} {sp sp' : Word} {depth d j k k' : Nat}
  {w l n w' l' n' w₁ l₁ : List (Word × Nat)} {m m' : Memory} {r : Word × Nat}

/-- The frame of a callee meets no range that the caller relies on. -/
theorem frame_beside (stack : Stack G S sp depth) (fit : j ≤ depth) (held : Held G sp m r) :
    Apart (sp - BitVec.ofNat 64 j, j) r := fun x hit other => by
  have low := stack.low
  have near := frame_hits (by omega) hit
  have := (held x other).high
  omega

/-- The callee allocates a frame of `j` bytes. -/
theorem Now.inner (h : Now G S A sp depth w l n k m) (split : d + j ≤ depth) (even : j % 8 = 0) :
    Now G S A (sp - BitVec.ofNat 64 j) d ((sp - BitVec.ofNat 64 j, j) :: w)
      ((sp - BitVec.ofNat 64 j, j) :: l) n k m := by
  have low := h.stack.low
  have high := h.stack.high
  have under := h.under
  have at_ := frame_nat (sp := sp) (n := j) (by omega)
  have inner x (hit : Hits (sp - BitVec.ofNat 64 j, j) x) := frame_hits (by omega) hit
  exact { h with
    stack := h.stack.below split even
    under := by omega
    able := List.forall_mem_cons.mpr ⟨fun x hit => by
      have := inner x hit
      refine ⟨(G.stack x (by omega) (by omega)).2, fun mine => ?_, fun own => ?_⟩
      · have := G.records_off x mine
        omega
      · have := h.world.off x own
        omega, h.able⟩
    held := List.forall_mem_cons.mpr ⟨fun x hit => by
      have := inner x hit
      refine ⟨h.world.stack x (by omega) (by omega), fun mine => ?_, .inr (by omega)⟩
      have := G.records_off x mine
      omega, fun s mem => (h.held s mem).deeper (by omega)⟩
    mine := List.forall_mem_cons.mpr ⟨fun x hit safe _ => by
      have := inner x hit
      have := safe.high
      omega, h.mine⟩ }

/-- Behind the return, the caller goes on with its own stack pointer. -/
theorem Now.outer (was : Now G S A sp depth w l n k m) (run : Now G S A sp' d w' l' n' k' m')
    (able : ∀ r ∈ w₁, r ∈ w ∨ r ∈ w') (held : ∀ r ∈ l₁, Held G sp m' r) :
    Now G S A sp depth w₁ l₁ n' k' m' := { run with
  stack := was.stack
  under := was.under
  able := fun r mem => (able r mem).elim (was.able r) (run.able r)
  held := held
  mine := fun r mem => (able r mem).elim (was.mine r) (run.mine r) }

/-- A new object is not on the stack. -/
theorem Now.above (h : Now G S A sp depth w l n k m) (mem : r ∈ n) : Off G r := fun x hit => by
  by_contra! both
  obtain ⟨_, bad, _⟩ := (h.made r mem x hit).2.2.2 (h.first.stack x (by omega) (by omega))
  cases bad

end BtcLean.Impl.ISA.RV64.Go
