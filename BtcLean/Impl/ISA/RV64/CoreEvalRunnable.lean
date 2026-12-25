import BtcLean.Impl.ISA.RV64.CoreEvalSimple

/-!
  # Scripts that RV64 EvalScript runs like the reference

  The proof of EvalScript needs a proof for each opcode of the script, a
  bound on the storage requests, and a reference result other than the error
  for a number that is too long. One condition collects them, so callers do
  not depend on the set of proved opcodes.

  Checked claims:
  * EvalScript agrees with the reference on every such script.
  * Every script of the single-key templates is one.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (Budgeted SimpleOpcode SimpleScript)
open BtcLean.Script (SpendContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend hiding Linked

/-- Every opcode of the script has a proof, `need` storage requests are
enough, and the reference does not stop at a number that is too long. -/
def Runnable (flags : Script.Flags) (ctx : SpendContext) (need : Nat) (code : List UInt8)
    (stack : List (List UInt8)) : Prop :=
  ∃ (P : UInt8 → Prop) (cost : UInt8 → Nat), (∀ op, P op → OpcodeRuns (cost op) op) ∧
    Budgeted P cost need code ∧
    Script.eval flags .base (ctx.signatureChecker none none) 0 code stack ≠ .error .invalidNumber

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell exec out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap need n : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags} {code : List UInt8}
  {stack : List (List UInt8)} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- Scripts of the single-key templates need at most 24 requests for each
token. -/
theorem runnable_simple (simple : SimpleScript n code) :
    Runnable flags ctx (24 * n) code stack :=
  ⟨SimpleOpcode, fun _ => 23, fun _ => simpleRuns, simpleBudget simple,
    Spend.eval_ne_invalidNumber rfl (fun _ => SimpleOpcode.not_readsNumber) simple.budgeted⟩

/-- EvalScript has the result of the reference interpreter. -/
theorem evalRunnable (services : Services p H lib S base encode pair)
    (fixed : EvalFixed p H lib S base u.mem cell E)
    (spend : EvalSpend p H S base E table tx cache ctx flags .base)
    (entry : EvalEntry p H S base E exec out cap rows mine (k + need) u)
    (runs : Runnable flags ctx need E.code (stackItems rows)) (few : rows.length ≤ 1000)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine k
      (Script.eval flags .base (ctx.signatureChecker none none) 0 E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  have ⟨_, _, each, covered, numbers⟩ := runs
  evalScript each services fixed spend entry covered few numbers next

end BtcLean.Impl.ISA.RV64.CoreEval
