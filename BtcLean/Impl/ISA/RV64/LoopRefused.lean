import BtcLean.Impl.ISA.RV64.LoopEndNeeds
import BtcLean.Impl.ISA.RV64.LoopJudgeCode
import BtcLean.Impl.ISA.RV64.LoopOver
import BtcLean.Impl.ISA.RV64.LoopPassed

/-!
  # Step returns the error of a function that it called

  Checked claims:
  * The loop returns the error too.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {r : Nat → Word}
  {link : Word} {S : Scripts} {n cost : Nat} {rs : List (Word × Nat)}

/-- Step returned the error of a callee, and the loop returns it. -/
theorem Passing.breaks (h : Passing j w (btcdRV64ExecuteLoopBase + word 40) link n rs cost m heap)
    (N : EndNeeds j lib S) {u : State}
    (there : CheckedArrives j.p u (Stepping.Declined (w.a.sp - word 256)
      (btcdRV64ExecuteLoopBase + word 40) r heap)) (thread : r 27 = w.g) (bad : r 10 ≠ 0) :
    Served j.p lib (Over j w link rs False m) u := by
  refine Served.block there fun ⟨pc, r1, m1⟩ ⟨pc1, sp1, g1, _, res1, mem1⟩ => ?_
  dsimp only at pc1 sp1 g1 res1 mem1
  rw [show btcdRV64ExecuteLoopBase + word 40 &&& ~~~1 = btcdRV64ExecuteLoopBase + word 40 by
    decide] at pc1
  subst pc1 mem1
  refine Served.block (Loop.breaks (N.loop _ _ h.extra) h.frames.frame h.frames.area.2 h.hold
    (sp1.trans (BitVec.sub_add_cancel _ _)) (g1.trans thread) (by rw [res1]; exact bad))
    fun t ⟨pc3, sp3, g3, res, mem3⟩ => .done ⟨pc3, sp3, g3, iff_of_false res id, cost, ?_⟩
  rw [mem3]
  exact h.spent

end BtcLean.Impl.ISA.RV64.Loop
