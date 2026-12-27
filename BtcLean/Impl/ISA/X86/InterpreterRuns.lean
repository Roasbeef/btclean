import BtcLean.Impl.ISA.X86.InterpreterSimple

/-!
  # What a caller needs to know about an EvalScript run on x86-64

  The witness functions call EvalScript on scripts of any kind. Their proofs
  use only the result for the script and the stack at hand.

  Checked claims:
  * Every script whose opcodes have a proof has the result of the reference
    interpreter. The simple scripts are among them.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (Budgeted SimpleScript)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion CheckContext ScriptError)
open BtcLean.Secp256k1 (Point)

/-- Every call of EvalScript with this script, stack and signature version
returns `result`. It makes at most `cost` storage requests. -/
def EvalRuns (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (fs flags checker version : Word) (code : List UInt8)
    (items : List (List UInt8)) (cost : Nat)
    (result : Except ScriptError (List (List UInt8))) : Prop :=
  ∀ {E : EvalCall} {exec out : Word} {cap : Nat} {rows : List StackRow}
    {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop},
    EvalCaller p H lib S base u.mem fs E → E.code = code → E.flags = flags →
    E.checker = checker → E.version = version → stackItems rows = items →
    EvalEntry p H S base fs E exec out cap rows mine (k + cost) u →
    (∀ v out cap rows, EvalDone p H S base u.mem fs E mine k result out cap rows v →
      Served p lib post v) → Served p lib post u

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {fs checker table tx cache : Word} {ctx : CheckContext} {flags : Script.Flags}
  {version : SigVersion} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {code : List UInt8} {items : List (List UInt8)}
  {tokens cost : Nat}

/-- A larger bound on the storage requests is also a bound. -/
theorem EvalRuns.more {larger : Nat} {result : Except ScriptError (List (List UInt8))}
    {flags version : Word}
    (runs : EvalRuns p H lib S base fs flags checker version code items cost result)
    (le : cost ≤ larger) :
    EvalRuns p H lib S base fs flags checker version code items larger result := by
  intro E exec out cap rows mine k u post caller same flags' checker' version' items' entry next
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  exact runs caller same flags' checker' version' items'
    { entry with work := (Nat.add_assoc k cost j ▸ entry.work).fewer } next

/-- A script whose opcodes have a proof has the result of the reference
interpreter, unless the reference stops at a number that is too long. -/
theorem evalRuns {P : UInt8 → Prop} {price : UInt8 → Nat}
    (runs : ∀ op, P op → EcdsaRuns (price op) op) (services : Services p H lib S base encode pair)
    (spend : ∀ E : EvalCall, E.checker = checker → E.flags = Eval.Consensus.argument flags →
      E.version = versionWord version → EvalSpend p H lib S base E table tx cache ctx flags version)
    (covered : Budgeted P price cost code) (few : items.length ≤ 4000000) (weight : Int)
    (numbers : Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight code
      items ≠
      .error .invalidNumber) :
    EvalRuns p H lib S base fs (Eval.Consensus.argument flags) checker (versionWord version) code
      items (cost + wide items.length)
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight code items) :=
        by
  intro E exec out cap rows mine k u post caller same flags' checker' version' items' entry next
  subst same items'
  exact evalScript runs services caller (spend E checker' flags' version')
    (by rwa [stackItems_length] at entry) covered (by rwa [stackItems_length] at few) numbers next

/-- A simple script has the result of the reference interpreter. -/
theorem evalRuns_simple (services : Services p H lib S base encode pair)
    (spend : ∀ E : EvalCall, E.checker = checker → E.flags = Eval.Consensus.argument flags →
      E.version = versionWord version → EvalSpend p H lib S base E table tx cache ctx flags version)
    (simple : SimpleScript tokens code) (few : items.length ≤ 4000000) (weight : Int) :
    EvalRuns p H lib S base fs (Eval.Consensus.argument flags) checker (versionWord version) code
      items (23 * tokens + wide items.length)
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight code items) :=
        by
  intro E exec out cap rows mine k u post caller same flags' checker' version' items' entry next
  subst same items'
  exact evalSimple services caller (spend E checker' flags' version')
    (by rwa [stackItems_length] at entry) simple (by rwa [stackItems_length] at few) next

end BtcLean.Impl.ISA.X86.Interpreter
