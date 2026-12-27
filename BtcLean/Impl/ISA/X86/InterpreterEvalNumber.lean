import BtcLean.Impl.ISA.X86.InterpreterEveryThrow
import BtcLean.Impl.ISA.X86.InterpreterRuns
import BtcLean.Impl.ISA.X86.InterpreterTapscript

/-!
  # Core x86-64 EvalScript on every script

  These theorems have no condition on the script and none on the numbers in
  it. In exchange they need `Throwing`, the assumption about the C++
  exception runtime: Core reports a number that is too long with an
  exception, which it catches at the end of EvalScript. The theorems in
  `InterpreterEval` do without this assumption and leave such numbers out.

  Checked claims:
  * `evalEvery`: before tapscript EvalScript has the result of the reference
    interpreter on every script and every stack of at most 4,000,000 elements.
  * `evalEveryTapscript`: the same for a tapscript of at most 4,000,000 bytes,
    with proofs of the three signature opcodes for the present call.
  * `evalRuns_every`: the first result for all calls with one script and one
    stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context SigVersion CheckContext)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base : Memory} {fs exec out table tx cache checker : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap cost : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : CheckContext} {flags : Script.Flags} {version : SigVersion}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {weight : Int} {code : List UInt8} {items : List (List UInt8)}

/-- EvalScript has the result of the reference interpreter on every script
before tapscript. -/
theorem evalEvery (throwing : Throwing p H F lib S base)
    (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem fs E)
    (spend : EvalSpend p H lib S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base fs E exec out cap rows mine
      (k + (403 * E.code.length + wide rows.length)) u)
    (few : rows.length ≤ 4000000)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine k
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight E.code
        (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalEcdsa (long := True) (P := fun _ => True) (cost := fun _ => 402)
    (fun _ op _ old around => everyNumber throwing around old op) services caller spend entry
    (.uniform (fun _ => trivial) E.code) few (fun _ => trivial) next

/-- In the call `E`, wherever its reader stands, the handlers of the three
signature opcodes have the result of the reference for all operands and make
at most `cost` requests for storage each. -/
def SigningNumber (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs : Word) (E : EvalCall) (c : Context) (mine : List (Word × Nat))
    (cost : Nat) : Prop :=
  ∀ z, ∀ op ∈ signingOpcodes,
    OpcodeRunIf True p H lib S base start fs (E.at_ z) c mine cost op

/-- EvalScript has the result of the reference interpreter on every
tapscript. -/
theorem evalEveryTapscript (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base u.mem fs E table tx cache ctx c encode pair)
    (signing : SigningNumber p H lib S base u.mem fs E c mine cost)
    (entry : EvalEntry p H S base fs E exec out cap rows mine
      (k + (tapscriptNeed cost E.code.length + wide rows.length)) u)
    (tap : TapEntry u.mem E weight) (low : 0 ≤ weight) (high : weight < 2 ^ 63)
    (few : rows.length ≤ 4000000)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine k
      (Script.eval c.flags c.sigVersion c.checker weight E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u :=
  evalCall (long := True) (P := fun _ => True) (cost := fun _ => max 402 cost)
    (fun z op _ => tapNumber throwing (around.at_ z) (signing z) op) around
    (by rwa [← tapscriptNeed_room])
    (fun _ => ⟨tap, low, high⟩) (.uniform (fun _ => trivial) E.code) few (fun _ => trivial) next

/-- Every call with this script and this stack has the result of the
reference interpreter. -/
theorem evalRuns_every (throwing : Throwing p H F lib S base)
    (services : Services p H lib S base encode pair)
    (spend : ∀ E : EvalCall, E.checker = checker → E.flags = Eval.Consensus.argument flags →
      E.version = versionWord version → EvalSpend p H lib S base E table tx cache ctx flags version)
    (few : items.length ≤ 4000000) (weight : Int) :
    EvalRuns p H lib S base fs (Eval.Consensus.argument flags) checker (versionWord version) code
      items (403 * code.length + wide items.length)
      (Script.eval flags version (ctx.spendChecker.signatureChecker none none) weight code items) :=
        by
  intro E exec out cap rows mine k u post caller same flags' checker' version' items' entry next
  subst same items'
  exact evalEvery throwing services caller (spend E checker' flags' version')
    (by rwa [stackItems_length] at entry) (by rwa [stackItems_length] at few) next

end BtcLean.Impl.ISA.X86.Interpreter
