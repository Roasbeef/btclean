import BtcLean.Impl.ISA.LoopGiven

/-!
  # Opcodes that only use the main stack

  Most opcodes read and write only the main stack. Their contract mentions
  nothing else.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Script (ScriptError)

/-- What an opcode on the main stack may change: its argument slots, the depth
of the stack and the array of the stack. -/
def stackCells (pl : Place) (sp : Word) : List (Word × Nat) :=
  [slots sp, (pl.vm + 296, 8), (pl.main, 24 * pl.rows)]

/-- The memory after such an opcode. The rule gives the new stack or an
error. -/
def StackAfter (j : Job) (v : Visit) (m : Memory) (out : Except ScriptError (List (List UInt8)))
    (err : Word) (heap : Memory) : Prop :=
  GoSpent j.H v.a.sp (stackCells j.pl v.a.sp) j.fee m heap ∧
    match out with
    | .ok stack => err = 0 ∧ ∃ (J : Word → Prop) (items : List Item),
        (∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x) ∧ stack = items.map Item.bytes ∧
        Stacked j.p (fun x => v.I x ∨ J x) heap (j.pl.vm + 296) j.pl.main j.pl.rows items
    | .error _ => err ≠ 0

end BtcLean.Impl.ISA.Loop
