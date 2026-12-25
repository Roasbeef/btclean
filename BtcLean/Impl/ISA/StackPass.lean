import BtcLean.Impl.ISA.ScriptStackPair

/-!
  # The result of a pass of an item between two script stacks

  btcd has two script stacks. Two opcodes take the top item of one stack and push
  it to the other one.

  Checked claims:
  * The definition covers both cases. An empty first stack gives an error, and
    otherwise the top item of the first stack is on top of the second one.
-/

namespace BtcLean.Impl.ISA.ScriptStack

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)

/-- The first stack had the items `xs` and the second one the items `ys`. The
function returned the error word `err`, and it had `n` bytes of argument slots. -/
def Passed (H : GoHeap) (sp stk main : Word) (slots : Nat) (stk' main' : Word) (slots' n cost : Nat)
    (m : Memory) (err : Word) (heap : Memory) (xs ys : List Item) : Prop :=
  GoSpent H sp (ranges stk main slots ++ ranges stk' main' slots' ++ [(sp + 8, n)]) cost m heap ∧
    match xs with
    | [] => err ≠ 0
    | x :: rest => err = 0 ∧ Holds heap stk main slots rest ∧ Holds heap stk' main' slots' (x :: ys)

end BtcLean.Impl.ISA.ScriptStack
