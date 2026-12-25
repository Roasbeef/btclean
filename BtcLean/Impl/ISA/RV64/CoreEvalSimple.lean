import BtcLean.Impl.ISA.RV64.CoreEvalCheck
import BtcLean.Impl.ISA.RV64.CoreEvalDup
import BtcLean.Impl.ISA.RV64.CoreEvalEqual
import BtcLean.Impl.ISA.RV64.CoreEvalHash
import BtcLean.Impl.ISA.RV64.CoreEvalPush
import BtcLean.Impl.ISA.RV64.CoreEvalScript
import BtcLean.Impl.ISA.Spend.ReadsNumber

/-!
  # The opcodes of the single-key templates on RV64

  These opcodes are enough for P2PK, P2PKH and the hash check of P2SH.

  Checked claims:
  * `evalSimple`: EvalScript agrees with the reference on every script of
    these opcodes, with at most 24 storage requests for each token.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (Budgeted SimpleOpcode SimpleScript)
open BtcLean.Script (SigVersion SpendContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend hiding Linked

variable {op : UInt8} {cost cost' : Nat}

/-- A larger bound on the storage requests is also a bound. -/
theorem OpcodeRuns.more (runs : OpcodeRuns cost op) (le : cost ≤ cost') : OpcodeRuns cost' op := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k data next s L u post
    around at_ numbers done
  refine runs around { at_ with between := Between.fewer (j := cost' - cost) ?_ } numbers done
  rw [show k + cost + (cost' - cost) = k + cost' by omega]
  exact at_.between

/-- All opcodes of the single-key templates. -/
theorem simpleRuns (simple : SimpleOpcode op) : OpcodeRuns 23 op := by
  rcases simple with push | named
  · refine OpcodeRuns.more (StackRuns.opcode ?_ (pushRuns push)) (by decide)
    rw [Script.Interpreter.Opcode.ofByte_of_le push]
    exact id
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl | rfl | rfl
    · exact OpcodeRuns.more (StackRuns.opcode id dupRuns) (by decide)
    · exact OpcodeRuns.more (StackRuns.opcode id hashRuns) (by decide)
    · exact OpcodeRuns.more (StackRuns.opcode id equalRuns) (by decide)
    · exact OpcodeRuns.more (StackRuns.opcode id equalVerifyRuns) (by decide)
    · exact StackRuns.opcode id checkSigRuns

/-- The storage requests of a simple script. -/
theorem simpleBudget {n : Nat} {code : List UInt8} (h : SimpleScript n code) :
    Budgeted SimpleOpcode (fun _ => 23) (24 * n) code := by
  induction h using SimpleScript.rule with
  | done => exact .done
  | @broken n _ _ read => exact .broken (k := 24 * n + 23) read
  | token read simple _ ih => exact .token read simple ih

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap tokens : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {weight : Int}

/-- EvalScript has the result of the reference interpreter on every script of
these opcodes. -/
theorem evalSimple (services : Services p H lib S base encode pair)
    (fixed : EvalCaller p H lib S base u.mem cell E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base E exec out cap rows mine (k + 24 * tokens) u)
    (simple : SimpleScript tokens E.code) (few : rows.length ≤ 1000)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine k
      (Script.eval flags version (ctx.signatureChecker none none) weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalScript (fun _ => simpleRuns) services fixed spend entry (simpleBudget simple) few
    (Spend.eval_ne_invalidNumber (by rcases spend.ecdsa with eq | eq <;> rw [eq] <;> rfl)
      (fun _ => SimpleOpcode.not_readsNumber) simple.budgeted) next

end BtcLean.Impl.ISA.RV64.CoreEval
