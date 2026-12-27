import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.X86.Chain.HoldCall

/-!
  # Calls inside a reorganization on x86-64

  btcd's reorganizeChain calls verifyReorganizationValidity, and connectBestChain calls
  reorganizeChain. The callee works on the same storage as its caller. These rules describe
  the callee as a part of the run of its caller.

  Checked claims:
  * `HoldRun.perm`: the order of the ranges does not matter.
  * `HoldRun.cover`: the function can split its ranges.
  * `HoldCall.enter`: a callee has its own frame. It leaves the other ranges of the caller
    alone.
  * `HoldCall.leave`: behind the return, the caller owns the new objects of the callee.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView frame_nat)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {a b f f' g n n' : List (Word × Nat)} {s s' : BestStore} {t t' : Word}
  {l l' : List BlockHeader} {W W' : Word → Word} {c c' : CoinState} {depth d e e' k : Nat}
  {q q' q'' : Nat → Word} {m m' : Memory} {sp : Word}

/-- The order of the ranges does not matter. -/
theorem HoldRun.perm (run : HoldRun G V C S H f n s t l W c depth e q m) (perm : f'.Perm f) :
    HoldRun G V C S H f' n s t l W c depth e q m :=
  ⟨run.toHoldRun.perm perm, run.high, run.regs⟩

/-- The function can replace its ranges by parts of them. -/
theorem HoldRun.cover (run : HoldRun G V C S H f n s t l W c depth e q m) (sub : Covered f' f)
    (apart : f'.Pairwise Apart) : HoldRun G V C S H f' n s t l W c depth e q m :=
  ⟨run.toHoldRun.cover sub apart, run.high, run.regs⟩

/-- The callee can write its frame of `k` bytes and the ranges `a` of its caller. The frame has
room for the return address of the next callee. -/
theorem HoldCall.enter (run : HoldCall G V C S H f n s t l W c depth e q m)
    (at_ : sp = H.sp - BitVec.ofNat 64 k) (split : d + k ≤ depth) (even : k % 8 = 0)
    (some : 8 ≤ k) (use : Covered a f) (apart : a.Pairwise Apart) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r a) (regs : HoldRegs G (sp + 8#64) q') :
    HoldRun G V C S (H.inner sp b m) ((sp, k) :: a) n s t l W c d e q' m := by
  refine ⟨RV64.Chain.HoldRun.enter (q' := holdRegs sp G.thread) run.toHoldRun at_ split even use
    apart leave far rfl rfl, ?_, regs⟩
  have low : G.heap.floor + depth ≤ H.sp.toNat := run.now.stack.low
  have high := run.high
  subst at_
  change (H.sp - BitVec.ofNat 64 k).toNat + 8 ≤ G.top
  rw [frame_nat (by omega)]
  omega

/-- The caller goes on with the new objects `g` of the callee and with the coins. -/
theorem HoldCall.leave (was : HoldCall G V C S H f n s t l W c depth e q m)
    (run : HoldRun G V C S (H.inner sp b m) f' n' s' t' l' W' c' d e' q' m')
    (use : ∀ r ∈ a, r ∈ f') (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ a ++ b, Hits u x)
    (sub : g.Sublist f') (news : ∀ r ∈ g, r ∈ n') (away : ∀ r ∈ g, Away r a)
    (top : q'' 4 = q 4 + 8#64) (same : Keeps savedGo q'' q) (forward : Forward q'') :
    HoldRun G V C S H (g ++ f) n' s' t' l' W' c' depth e' q'' m' :=
  was.back (RV64.Chain.HoldRun.leave (q'' := holdRegs H.sp G.thread) was.toHoldRun run.toHoldRun use
    cover sub news away rfl rfl) top same forward

end BtcLean.Impl.ISA.X86.Chain
