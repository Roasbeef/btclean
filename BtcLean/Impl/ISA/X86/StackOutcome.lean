import BtcLean.Impl.ISA.LoopShuffle
import BtcLean.Impl.ISA.X86.NewItem

/-!
  # The result of an opcode function that pushes a new item on x86-64

  Checked claims:
  * If such a function leaves the stack of the Script rule or returns an error
    exactly when the rule fails, then it meets the contract of the loop.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler (Answer Items ground)
open BtcLean.Impl.ISA.Loop (Job Visit Given StackAfter item_kept)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Holds ranges)
open BtcLean.Script (ScriptError)

/-- A function that removes some items and pushes one, at its return. With nil
in `err` the top item is new, and the others were on the stack `xs`. -/
def StackOutcome (p : Permissions) (H : GoHeap) (stk main : Word) (slots : Nat) (xs : List Item)
    (m heap : Memory) (err : Word) : Except ScriptError (List (List UInt8)) → Prop
  | .ok out => err = 0 ∧ ∃ x ys, out = x.bytes :: ys.map Item.bytes ∧ NewItem p H x m heap ∧
      Holds heap stk main slots (x :: ys) ∧ ∀ y ∈ ys, y ∈ xs
  | .error _ => err ≠ 0

variable {p : Permissions} {H : GoHeap} {stk main err : Word} {slots n cost : Nat}
  {xs ys : List Item} {m heap : Memory} {a b : Except ScriptError (List (List UInt8))}
  {j : Job} {v : Visit}

/-- The kind of an error does not matter. -/
theorem StackOutcome.same (h : StackOutcome p H stk main slots xs m heap err a)
    (same : Handler.Same a b) : StackOutcome p H stk main slots xs m heap err b := by
  unfold Handler.Same at same
  cases a <;> cases b <;> cases same <;> exact h

/-- The function was called with more items. -/
theorem StackOutcome.wider (h : StackOutcome p H stk main slots ys m heap err a)
    (sub : ∀ y ∈ ys, y ∈ xs) : StackOutcome p H stk main slots xs m heap err a := by
  cases a with
  | error e => exact h
  | ok out =>
    obtain ⟨zero, x, zs, same, new, holds, inner⟩ := h
    exact ⟨zero, x, zs, same, new, holds, fun z mem => sub z (inner z mem)⟩

private theorem count_slot (a : Word) : a + 288 + 8 = a + 296 := by bv_decide

/-- Such a function meets the contract of the loop. -/
theorem StackOutcome.after
    (done : StackOutcome j.p j.H (j.pl.vm + 288) j.pl.main j.pl.rows xs m heap err a) (g : Given j v
      m)
    (st : Items (ground j v m) xs m) (fits : n ≤ 40) (fee : cost ≤ j.fee)
    (spent : GoSpent j.H v.a.sp (ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++ [(v.a.sp + 8, n)])
      cost m heap) : StackAfter j v m a err heap := by
  have top := g.area.2
  have cells : ∀ q ∈ ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++ [(v.a.sp + 8, n)],
      ∃ r ∈ Handler.spots j.pl.vm j.pl.main j.pl.rows (v.a.sp + 8) n, Inside q r := fun q mem => by
    rw [ranges, count_slot] at mem
    refine ⟨q, ?_, .refl q⟩
    simp only [Handler.spots, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem ⊢
    tauto
  have slim := spent.mono cells
  refine Answer.after (cost := cost) ?_ fee ?_
  · cases a with
    | error e => exact done
    | ok out =>
      obtain ⟨zero, x, ys, rfl, ⟨J, new, at_⟩, holds, sub⟩ := done
      have still : ∀ y, v.I y → heap y = m y := g.stage.still (o := 8) (n := n) (cost := cost)
        slim (by omega)
      refine ⟨zero, J, x :: ys, new, rfl, holds.stacked
        (count_slot _).symm fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact item_kept at_ fun z mine => ⟨.inr mine, rfl⟩
      exact item_kept (st.2.2.2 y (sub y mem)) fun z mine => ⟨.inl mine, still z mine⟩
  refine slim.mono fun q mem => ?_
  simp only [Handler.spots, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by dsimp only; omega⟩
  · exact ⟨_, .tail _ (.head _), .refl _⟩
  exact ⟨_, .tail _ (.tail _ (.head _)), .refl _⟩

end BtcLean.Impl.ISA.X86
