import BtcLean.Impl.ISA.Core.StackVector
import BtcLean.Impl.ISA.RV64.CoreCallSite
import BtcLean.Impl.ISA.RV64.CoreEvalCallData
import BtcLean.Impl.ISA.RV64.CoreStorage
import BtcLean.Impl.ISA.Spend.StatusCode

/-!
  # The result of EvalScript on RV64

  This names what EvalScript leaves to its caller.

  Checked claims:
  * This module states a contract. It has no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Script (ScriptError)
open CoreSpend

/-- The return value for a reference result. -/
def verdictWord {α : Type} : Except ScriptError α → Word
  | .ok _ => 1
  | .error _ => 0

/-- The status for a reference result. -/
def statusOf {α : Type} : Except ScriptError α → Word
  | .ok _ => 0
  | .error e => (Spend.statusCode e).zeroExtend 64

/-- The state of the caller after EvalScript. The result is the reference
stack or the reference error. -/
structure EvalDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (E : EvalCall) (mine : List (Word × Nat)) (k : Nat)
    (result : Except ScriptError (List (List UInt8))) (out : Word) (cap : Nat)
    (rows : List StackRow) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (E.sp + 1744#64) E.g E.back v
  /-- The return value. -/
  value : v.regs 10 = verdictWord result
  /-- The status word. -/
  status : readLE v.mem E.err 4 = statusOf result
  /-- The contents of the script stack after a success. -/
  items : ∀ stack, result = .ok stack → stackItems rows = stack
  /-- The script stack. -/
  stack : StackVector v.mem E.vec out cap rows
  /-- Its headers are aligned. -/
  even : out.toNat % 8 = 0
  /-- Its elements are short. -/
  short : ∀ row ∈ rows, row.bytes.length ≤ 520
  /-- The storage. -/
  work : HeapWork H S base v.mem (stackBlocks out cap rows ++ mine) k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H E.ranges start v.mem news ∧ ∀ b ∈ stackBlocks out cap rows, b ∈ news

end BtcLean.Impl.ISA.RV64.CoreEval
