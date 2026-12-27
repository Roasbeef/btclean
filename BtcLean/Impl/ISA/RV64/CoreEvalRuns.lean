import BtcLean.Impl.ISA.RV64.CoreEvalSimple

/-!
  # What a caller needs to know about an EvalScript run on RV64

  The witness functions call EvalScript on scripts of any kind. Their proofs
  use only the result for the script and the stack at hand.

  Checked claims:
  * The simple scripts have the result of the reference interpreter.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript)
open BtcLean.Script (SigVersion CheckContext ScriptError)
open BtcLean.Secp256k1 (Point)
open CoreSpend hiding Linked

/-- Every call of EvalScript with this script, stack and signature version
returns `result`. It makes at most `cost` storage requests. -/
def EvalRuns (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell flags checker version : Word) (code : List UInt8)
    (items : List (List UInt8)) (cost : Nat)
    (result : Except ScriptError (List (List UInt8))) : Prop :=
  ∀ {E : EvalCall} {exec out : Word} {cap : Nat} {rows : List StackRow}
    {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop},
    EvalCaller p H lib S base u.mem cell E → E.code = code → E.flags = flags →
    E.checker = checker → E.version = version → stackItems rows = items →
    EvalEntry p H S base E exec out cap rows mine (k + cost) u →
    (∀ v out cap rows, EvalDone p H S base u.mem E mine k result out cap rows v →
      Served p lib post v) → Served p lib post u

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {cell checker table tx cache : Word} {ctx : CheckContext} {flags : Script.Flags}
  {version : SigVersion} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64} {code : List UInt8} {items : List (List UInt8)}
  {tokens : Nat}

/-- A larger bound on the storage requests is also a bound. -/
theorem EvalRuns.more {larger cost : Nat} {result : Except ScriptError (List (List UInt8))}
    {flags version : Word}
    (runs : EvalRuns p H lib S base cell flags checker version code items cost result)
    (le : cost ≤ larger) :
    EvalRuns p H lib S base cell flags checker version code items larger result := by
  intro E exec out cap rows mine k u post caller same flags' checker' version' items' entry next
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  exact runs caller same flags' checker' version' items'
    { entry with work := (Nat.add_assoc k cost j ▸ entry.work).fewer } next

/-- A simple script has the result of the reference interpreter. -/
theorem evalRuns_simple (services : Services p H lib S base encode pair)
    (spend : ∀ E : EvalCall, E.checker = checker → E.flags = X86.Eval.Consensus.argument flags →
      E.version = versionWord version → EvalSpend p H lib S base E table tx cache ctx flags version)
    (simple : SimpleScript tokens code) (few : items.length ≤ 4000000) (weight : Int) :
    EvalRuns p H lib S base cell (X86.Eval.Consensus.argument flags) checker (versionWord version)
      code items (24 * tokens + wide items.length)
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight code items) :=
        by
  intro E exec out cap rows mine k u post fixed same flags' checker' version' items' entry next
  subst same items'
  exact evalSimple services fixed (spend E checker' flags' version')
    (by rwa [stackItems_length] at entry) simple (by rwa [stackItems_length] at few) next

end BtcLean.Impl.ISA.RV64.CoreEval
