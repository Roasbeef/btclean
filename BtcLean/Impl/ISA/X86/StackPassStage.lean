import BtcLean.Impl.ISA.X86.StackMethod
import BtcLean.Impl.ISA.StackPass

/-!
  # A stack method that uses two stacks on x86-64

  OP_TOALTSTACK and OP_FROMALTSTACK change one stack of the engine first and then
  the other one.

  Checked claims:
  * After the changes of the first stack the routine still knows the second one,
    and the other way around.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Beside Owned Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields)

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g stk main stk' main' : Word}
  {depth slots slots' cost more : Nat} {I : Word → Prop} {start first m heap : Memory}
  {l l' : Fields} {xs ys zs : List Item}

/-- The routine goes on with the second stack. Its changes count from here. -/
theorem StackStage.other
    (b : StackStage p H L (ranges stk main slots) sp g depth I start first stk main slots l cost xs
      m)
    (owned : Owned p H ⟨sp, depth, L.top⟩ I stk' main' slots' first)
    (holds : Holds first stk' main' slots' ys) (apart : Beside stk main slots stk' main' slots') :
    StackStage p H L (ranges stk' main' slots') sp g depth I start m stk' main' slots' l 0 ys
      m where
  stage := ⟨b.stage.kept, .refl⟩
  owned := owned.after b.stage.effect.grown
  holds := holds.beside owned apart b.stage.effect.spent (b.stage.kept.clear owned.source)
    (b.stage.kept.clear (owned.used holds))
  mine _ mem := mem

/-- The routine knows both stacks after its changes of the second one. -/
theorem StackStage.both
    (b : StackStage p H L (ranges stk main slots) sp g depth I start first stk main slots l cost xs
      m)
    (c : StackStage p H L (ranges stk' main' slots') sp g depth I start m stk' main' slots' l' more
      zs heap) (apart : Beside stk' main' slots' stk main slots) :
    Stage p H L (ranges stk main slots ++ ranges stk' main' slots') sp g depth I start first l'
        (cost + more) heap ∧
      Holds heap stk main slots xs ∧ Holds heap stk' main' slots' zs := by
  refine ⟨⟨c.stage.kept, ?_⟩, b.holds.beside b.owned apart c.stage.effect.spent
    (c.stage.kept.clear b.owned.source) (c.stage.kept.clear (b.owned.used b.holds)), c.holds⟩
  refine (b.stage.effect.mono fun q mem => ⟨q, ?_, .refl q⟩).trans
    (c.stage.effect.mono fun q mem => ⟨q, ?_, .refl q⟩)
  · exact (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _
      (List.mem_append_left _ mem)) (List.mem_append_right _)
  exact (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _
    (List.mem_append_right _ mem)) (List.mem_append_right _)

end BtcLean.Impl.ISA.X86
