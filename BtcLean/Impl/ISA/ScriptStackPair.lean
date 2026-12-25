import BtcLean.Impl.ISA.ScriptStack

/-!
  # Two script stacks side by side

  OP_TOALTSTACK and OP_FROMALTSTACK take an item from one stack of the engine and
  push it to the other one.

  Checked claims:
  * A routine that changes one stack keeps the items of the other stack.
-/

namespace BtcLean.Impl.ISA.ScriptStack

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- What a routine changes in the first object lies outside the second one. -/
def Beside (stk main : Word) (slots : Nat) (stk' main' : Word) (slots' : Nat) : Prop :=
  Clear (ranges stk main slots) stk' 24 ∧ Clear (ranges stk main slots) main' (24 * slots')

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {m heap : Memory}
  {stk main stk' main' : Word} {slots slots' cost : Nat} {xs : List Item}
  {rs : List (Word × Nat)}

/-- The second stack during changes of the first one and of the ranges `rs`. -/
theorem Holds.beside (h : Holds m stk' main' slots' xs) (o : Owned p H a I stk' main' slots' m)
    (b : Beside stk main slots stk' main' slots')
    (e : GoSpent H a.sp (ranges stk main slots ++ rs) cost m heap) (header : Clear rs stk' 24)
    (items : Clear rs main' (24 * xs.length)) : Holds heap stk' main' slots' xs := by
  have room := h.room
  refine h.after o e (fun r mem => ?_) fun r mem => ?_
  · exact (List.mem_append.mp mem).elim (b.1 r) (header r)
  refine (List.mem_append.mp mem).elim (fun mem => ?_) (items r)
  simpa using (b.2 r mem).field 0 (24 * xs.length) (by omega)

end BtcLean.Impl.ISA.ScriptStack
