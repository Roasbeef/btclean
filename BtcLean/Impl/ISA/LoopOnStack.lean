import BtcLean.Impl.ISA.LoopStackPart

/-!
  # The rule of an opcode that only uses the main stack

  Checked claims:
  * If the rule of an opcode only changes the main stack, then a proof for the
    main stack is a proof for the whole state of the loop.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Script (Context Opcode ScriptError)
open BtcLean.Script.Interpreter (execute)

/-- The new main stack for the pushed bytes and the old main stack. -/
abbrev StackRule := List UInt8 → List (List UInt8) → Except ScriptError (List (List UInt8))

/-- The rule of the opcode is this rule on the main stack. -/
def OnStack (ctx : Context) (op : UInt8) (rule : StackRule) : Prop :=
  (Opcode.ofByte op).isConditional = false ∧ ∀ data next st, execute ctx data next
    (Opcode.ofByte op) st = (rule data st.stack).map fun s => { st with stack := s }

/-- The contract for the main stack gives the contract for the opcode. -/
theorem OnStack.after {j : Job} {v : Visit} {m heap : Memory} {err : Word} {rule : StackRule}
    (same : OnStack j.ctx v.op rule) (g : Given j v m)
    (h : StackAfter j v m (rule v.data.bytes v.st.stack) err heap) :
    After j v m (opcodeRule j.ctx v.op v.data.bytes v.next v.st) err heap := by
  rw [(g.executed same.1).2, same.2]
  exact h.after g

end BtcLean.Impl.ISA.Loop
