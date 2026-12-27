import BtcLean.Impl.ISA.LoopSize
import BtcLean.Impl.ISA.ScriptStackEngine

/-!
  # A new item on the main stack at the end of an opcode

  OP_SIZE and OP_EQUAL push an item whose bytes the function has just allocated.

  Checked claim: a function that leaves such an item on top of some of the old
  items meets the contract of the loop.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler (Items ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Script (ScriptError)

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word} {n cost : Nat}
  {items rest : List Item} {x : Item}

/-- The function pushed one new item. -/
theorem Given.renewed {out : List (List UInt8)} (g : Given j v m)
    (st : Items (ground j v m) items m) (nil : err = 0)
    (same : out = x.bytes :: rest.map Item.bytes) (sub : ∀ y ∈ rest, y ∈ items)
    (new : ∃ J : Word → Prop, (∀ y, J y → j.H.live heap y ∧ ¬j.H.live m y) ∧ x.At j.p J heap)
    (holds : ScriptStack.Holds heap (j.pl.vm + 288) j.pl.main j.pl.rows (x :: rest)) (fits : n ≤ 40)
    (fee : cost ≤ j.fee)
    (spent : GoSpent j.H v.a.sp (ranges (j.pl.vm + 288) j.pl.main j.pl.rows ++ [(v.a.sp + 8, n)])
      cost m heap) : StackAfter j v m (.ok out) err heap := by
  have top := g.area.2
  obtain ⟨J, fresh, at_⟩ := new
  have still : ∀ y, v.I y → heap y = m y := by
    refine g.stage.still (o := 8) (n := n) (cost := cost) (spent.wider (fun r mem => ?_) le_rfl)
      (by omega)
    rw [ranges, show j.pl.vm + 288 + 8 = j.pl.vm + 296 from BitVec.add_assoc _ _ _] at mem
    simp only [Handler.spots, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at mem ⊢
    tauto
  refine g.answered ?_ fits fee spent
  refine ⟨nil, J, x :: rest, fresh, same, holds.stacked
    (show j.pl.vm + 296 = j.pl.vm + 288 + 8 from (BitVec.add_assoc j.pl.vm 288 8).symm)
    fun y mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact item_kept at_ fun y mine => ⟨.inr mine, rfl⟩
  exact item_kept (st.2.2.2 y (sub y mem)) fun y mine => ⟨.inl mine, still y mine⟩

end BtcLean.Impl.ISA.Loop
