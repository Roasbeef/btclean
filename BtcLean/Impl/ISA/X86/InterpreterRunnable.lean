import BtcLean.Impl.ISA.X86.InterpreterRuns

/-!
  # Scripts that x86-64 EvalScript runs like the reference

  The proof of EvalScript needs a proof for each opcode of the script, a
  bound on the storage requests, and a reference result other than the error
  for a number that is too long. One condition collects them, so callers do
  not depend on the set of proved opcodes.

  Checked claims:
  * EvalScript agrees with the reference on every such script.
  * Every script of the single-key templates is one.
  * If all opcodes have a proof, every script is one, unless the reference
    stops at a number that is too long.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (Budgeted SimpleOpcode SimpleScript)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion SpendContext)
open BtcLean.Secp256k1 (Point)

/-- Every opcode of the script has a proof, `need` storage requests are
enough, and the reference does not stop at a number that is too long. -/
def Runnable (version : SigVersion) (flags : Script.Flags) (ctx : SpendContext) (need : Nat)
    (code : List UInt8) (stack : List (List UInt8)) : Prop :=
  ∃ (P : UInt8 → Prop) (cost : UInt8 → Nat), (∀ op, P op → EcdsaRuns (cost op) op) ∧
    Budgeted P cost need code ∧
    Script.eval flags version (ctx.signatureChecker none none) 0 code stack ≠
      .error .invalidNumber

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {fs exec out table tx cache checker : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap need n price : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
  {code : List UInt8} {stack : List (List UInt8)} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- Scripts of the single-key templates need at most 23 requests for each
token. -/
theorem runnable_simple (simple : SimpleScript n code)
    (ecdsa : version = .base ∨ version = .witnessV0 := by first | exact .inl rfl | exact .inr rfl) :
    Runnable version flags ctx (23 * n) code stack :=
  ⟨SimpleOpcode, fun _ => 22, fun _ => simpleRuns, simple.budgeted,
    Spend.eval_ne_invalidNumber (by rcases ecdsa with eq | eq <;> rw [eq] <;> rfl)
      (fun _ => SimpleOpcode.not_readsNumber) simple.budgeted⟩

/-- If every opcode has a proof with the same bound, only the numbers are
left to check. -/
theorem runnable_all (table : ∀ op, EcdsaRuns price op)
    (numbers : Script.eval flags version (ctx.signatureChecker none none) 0 code stack ≠
      .error .invalidNumber) :
    Runnable version flags ctx ((price + 1) * code.length) code stack :=
  ⟨fun _ => True, fun _ => price, fun op _ => table op, .uniform (fun _ => trivial) code, numbers⟩

/-- EvalScript has the result of the reference interpreter. -/
theorem evalRunnable (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem fs E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base fs E exec out cap rows mine (k + need) u)
    (runs : Runnable version flags ctx need E.code (stackItems rows)) (few : rows.length ≤ 1100)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine k
      (Script.eval flags version (ctx.signatureChecker none none) 0 E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  have ⟨_, _, each, covered, numbers⟩ := runs
  evalScript each services caller spend entry covered few numbers next

/-- So has every call with this script and this stack. -/
theorem Runnable.runs (runs : Runnable version flags ctx need code stack)
    (services : Services p H lib S base encode pair)
    (spend : ∀ E : EvalCall, E.checker = checker → E.flags = Eval.Consensus.argument flags →
      E.version = versionWord version → EvalSpend p H S base E table tx cache ctx flags version)
    (few : stack.length ≤ 1100) :
    EvalRuns p H lib S base fs (Eval.Consensus.argument flags) checker (versionWord version) code
      stack need (Script.eval flags version (ctx.signatureChecker none none) 0 code stack) :=
  have ⟨_, _, each, covered, numbers⟩ := runs
  evalRuns each services spend covered few 0 numbers

end BtcLean.Impl.ISA.X86.Interpreter
