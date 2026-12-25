import BtcLean.Impl.ISA.RV64.CoreEvalEveryThrow
import BtcLean.Impl.ISA.RV64.CoreEvalRuns

/-!
  # Core RV64 EvalScript without a condition on the numbers

  The theorems in `CoreEvalScript` leave out the scripts for which the
  reference stops at a number that is too long. Core reports such a number
  with an exception, which it catches at the end of EvalScript. The theorems
  here have no such condition. In exchange they need `Throwing`, the
  assumption about the C++ exception runtime.

  Checked claims:
  * `evalNumber`: before tapscript EvalScript has the result of the
    reference interpreter on every script of opcodes that have both proofs,
    `EcdsaRuns` and `LongNumber`.
  * `evalEvery`: if all opcodes have both, it has this result on every
    script and every stack of at most 1000 elements.
  * `evalEveryTapscript`: the same for a tapscript, with proofs of the three
    signature opcodes for the present call.
  * `evalRuns_every`: the second result for all calls with one script and
    one stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (Budgeted)
open BtcLean.Script (Context SigVersion SpendContext)
open BtcLean.Secp256k1 (Point)
open CoreSpend hiding Linked

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base : Memory} {cell exec out table tx cache checker : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {j k cap price price' : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {weight : Int} {code : List UInt8} {items : List (List UInt8)}

/-- EvalScript has the result of the reference interpreter on every script of
opcodes with both proofs. -/
theorem evalNumber {P : UInt8 → Prop} {cost : UInt8 → Nat}
    (runs : ∀ op, P op → EcdsaRuns (cost op) op) (throws : ∀ op, P op → LongNumber op)
    (enough : ∀ op, P op → 3 ≤ cost op) (throwing : Throwing p H F lib S base)
    (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem cell E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base E exec out cap rows mine (j + k) u)
    (covered : Budgeted P cost k E.code) (few : rows.length ≤ 1000)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine j
      (Script.eval flags version (ctx.signatureChecker none none) weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalEcdsa (long := True)
    (fun _ op mem old around =>
      ecdsaNumber throwing around old (runs op mem) (throws op mem) (enough op mem))
    services caller spend entry covered few (fun _ => trivial) next

/-- EvalScript has the result of the reference interpreter on every script
before tapscript, if every opcode has both proofs. -/
theorem evalEvery (table_ : ∀ op, EcdsaRuns price op) (throws : ∀ op, LongNumber op)
    (enough : 3 ≤ price) (throwing : Throwing p H F lib S base)
    (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem cell E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base E exec out cap rows mine
      (k + (price + 1) * E.code.length) u)
    (few : rows.length ≤ 1000)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine k
      (Script.eval flags version (ctx.signatureChecker none none) weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalNumber (P := fun _ => True) (cost := fun _ => price) (fun op _ => table_ op)
    (fun op _ => throws op) (fun _ _ => enough) throwing services caller spend entry
    (.uniform (fun _ => trivial) E.code) few next

/-- In the call `E`, wherever its reader stands, the handlers of the three
signature opcodes have the result of the reference for all operands and make
at most `cost` requests for storage each. -/
def SigningNumber (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (E : EvalCall) (c : Context) (mine : List (Word × Nat))
    (cost : Nat) : Prop :=
  ∀ z, ∀ op ∈ signingOpcodes, OpcodeRunIf True p H lib S base start (E.at_ z) c mine cost op

/-- EvalScript has the result of the reference interpreter on every
tapscript. -/
theorem evalEveryTapscript (common : ∀ op ∉ signingOpcodes, OpcodeRuns price op)
    (throws : ∀ op, LongNumber op) (enough : 3 ≤ price) (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base u.mem cell E table tx cache ctx c encode pair)
    (signing : SigningNumber p H lib S base u.mem E c mine price')
    (entry : EvalEntry p H S base E exec out cap rows mine
      (k + tapscriptNeed (max price price') E.code.length) u)
    (tap : TapEntry u.mem E weight) (low : 0 ≤ weight) (high : weight < 2 ^ 63)
    (few : rows.length ≤ 1000)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem E mine k
      (Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalCall (long := True) (P := fun _ => True) (cost := fun _ => max price price')
    (fun z op _ => tapNumber throwing (around.at_ z) (common op) (throws op) enough (signing z))
    around entry (fun _ => ⟨tap, low, high⟩) (.uniform (fun _ => trivial) E.code) few
    (fun _ => trivial) next

/-- Every call with this script and this stack has the result of the
reference interpreter. -/
theorem evalRuns_every (table_ : ∀ op, EcdsaRuns price op) (throws : ∀ op, LongNumber op)
    (enough : 3 ≤ price) (throwing : Throwing p H F lib S base)
    (services : Services p H lib S base encode pair)
    (spend : ∀ E : EvalCall, E.checker = checker → E.flags = X86.Eval.Consensus.argument flags →
      E.version = versionWord version → EvalSpend p H S base E table tx cache ctx flags version)
    (few : items.length ≤ 1000) (weight : Int) :
    EvalRuns p H lib S base cell (X86.Eval.Consensus.argument flags) checker (versionWord version)
      code items ((price + 1) * code.length)
      (Script.eval flags version (ctx.signatureChecker none none) weight code items) := by
  intro E exec out cap rows mine k u post caller same flags' checker' version' items' entry next
  subst same items'
  exact evalEvery table_ throws enough throwing services caller (spend E checker' flags' version')
    entry (by rwa [stackItems_length] at few) next

end BtcLean.Impl.ISA.RV64.CoreEval
