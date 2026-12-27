import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.LoopOnStack
import BtcLean.Impl.ISA.LoopShuffle

/-!
  # OP_SIZE on the main stack

  Checked claims:
  * The rule here is the rule of the interpreter.
  * A function that changes only the main stack and its argument slots meets the
    contract of the loop if it returns the answer of the rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler (Answer ground)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Script (Context Opcode ScriptError ScriptNum.encode)

/-- The rule of OP_SIZE. -/
def sizeRule : StackRule := fun _ stack =>
  match stack with
  | [] => .error .invalidStackOperation
  | x :: _ => .ok (ScriptNum.encode x.length :: stack)

/-- It is the rule of the interpreter. -/
theorem size_rule (ctx : Context) : OnStack ctx 130 sizeRule := by
  refine ⟨rfl, fun _ _ st => ?_⟩
  obtain ⟨stack, _⟩ := st
  cases stack <;> rfl

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word} {n cost : Nat}

/-- An answer after changes of the main stack meets the contract of the loop. -/
theorem Given.answered {out : Except ScriptError (List (List UInt8))} (g : Given j v m)
    (h : Answer (ground j v m) m out err heap) (fits : n ≤ 40) (fee : cost ≤ j.fee)
    (spent : GoSpent j.H v.a.sp (ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++ [(v.a.sp + 8, n)])
      cost m heap) : StackAfter j v m out err heap := by
  have top := g.area.2
  refine Answer.after (cost := cost) h fee (spent.mono fun q mem => ?_)
  rw [ranges, show j.pl.vm + 288 + 8 = j.pl.vm + 296 from BitVec.add_assoc _ _ _] at mem
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, .tail _ (.head _), .refl _⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), .refl _⟩
  exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩

end BtcLean.Impl.ISA.Loop
