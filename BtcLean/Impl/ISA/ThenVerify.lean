import BtcLean.Impl.ISA.LoopStackAfter
import BtcLean.Impl.ISA.LoopVerify
import BtcLean.Impl.ISA.NumberRules

/-!
  # Opcodes that check their own result

  OP_NUMEQUALVERIFY does what OP_NUMEQUAL does and then what OP_VERIFY does. It
  has its own kind of error.

  Checked claims:
  * The rule of OP_NUMEQUALVERIFY only uses the main stack.
  * The contract of the loop does not depend on the kind of an error.
  * The two parts of such an opcode together follow its rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Handler (Same binaryStack binary_stack)
open BtcLean.Script (Context ScriptError castToBool)
open BtcLean.Script.Interpreter (binary boolNumber verifyTop)

/-- The rule of an opcode, followed by a check of the top item. A failed check
has the error `kind`. -/
def thenVerify (kind : ScriptError) (rule : StackRule) : StackRule := fun data stack =>
  match rule data stack with
  | .error e => .error e
  | .ok [] => .error .invalidStackOperation
  | .ok (x :: rest) => if castToBool x then .ok rest else .error kind

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word} {kind : ScriptError}
  {rule : StackRule} {data : List UInt8} {stack out : List (List UInt8)}
  {a b : Except ScriptError (List (List UInt8))}

/-- The kind of an error does not matter. -/
theorem StackAfter.same (h : StackAfter j v m a err heap) (same : Same a b) :
    StackAfter j v m b err heap := by
  unfold Same at same
  cases a <;> cases b <;> cases same <;> exact h

/-- An error of the first part is an error of the opcode. -/
theorem thenVerify_error {e : ScriptError} (h : rule data stack = .error e) :
    thenVerify kind rule data stack = .error e := by rw [thenVerify, h]

/-- After the first part the opcode does what OP_VERIFY does. -/
theorem thenVerify_ok (h : rule data stack = .ok out) :
    Same (verifyRule data out) (thenVerify kind rule data stack) := by
  rw [thenVerify, h]
  cases out with
  | nil => rfl
  | cons x rest => by_cases value : castToBool x <;> simp [verifyRule, value] <;> rfl

/-- OP_NUMEQUALVERIFY only uses the main stack. -/
theorem numEqualVerify_stack {ctx : Context} : OnStack ctx 0x9d (thenVerify .numEqualVerify
    fun _ => binaryStack (fun a b => boolNumber (a = b))) := by
  refine ⟨rfl, fun data _ st => ?_⟩
  change (binary _ st >>= verifyTop .numEqualVerify) = _
  rw [binary_stack, thenVerify]
  cases binaryStack (fun a b => boolNumber (a = b)) st.stack with
  | error e => rfl
  | ok out =>
    cases out with
    | nil => rfl
    | cons x rest =>
      change verifyTop .numEqualVerify { st with stack := x :: rest } = _
      unfold verifyTop
      by_cases value : castToBool x <;> simp [value] <;> rfl

/-- An opcode with two numbers does not make the stack larger. -/
theorem binary_shorter {f : Int → Int → Int} (h : binaryStack f stack = .ok out) :
    out.length ≤ stack.length := by
  unfold binaryStack at h
  aesop (add norm simp [bind, Except.bind])

end BtcLean.Impl.ISA.Loop
