import BtcLean.Impl.ISA.RV64.CoreProgramKey
import BtcLean.Impl.ISA.RV64.CoreProgramScript
import BtcLean.Impl.ISA.RV64.CoreScriptHashLibrary
import BtcLean.Impl.ISA.RV64.CoreScriptHashSpend
import BtcLean.Impl.ISA.Spend.SimpleLength
import BtcLean.Impl.ISA.Spend.WitnessItems

/-!
  # The verdict of VerifyWitnessProgram for version 0 on RV64

  VerifyWitnessProgram has one proof for each size of the program. Here they
  give the reference verdict for the whole call.

  Checked claims:
  * For a program of 20 bytes the function has the reference verdict for every
    witness.
  * For a program of 32 bytes it has the reference verdict if the script with
    the committed hash is simple.
  * For every other size it reports the wrong length.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (SimpleScript keyRule scriptRule keyRule_eq scriptRule_eq
  witnessResult)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendContext SpendError payToWitnessKeyHashScript verifyWitnessProgram)
open BtcLean.Secp256k1 (Point)
open CoreEval (EvalCall EvalSpend Services evalRuns_simple)
open CoreScriptHash (VerifyCall VerifySpend)
open CoreSpend hiding Linked

/-- For the program `program` of version 0 VerifyWitnessProgram has the
result `verdict` and makes at most `need` requests. -/
def ProgramRuns (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell : Word) (program : List UInt8) (flags checker vec : Word) (need : Nat)
    (verdict : Except SpendError Unit) : Prop :=
  ∀ {C : ProgramCall} {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop},
    C.cell = cell → C.hash = program → C.flags = flags → C.checker = checker →
    ProgramSetting p H lib S base u.mem C →
    ProgramEntry p H S base C vec mine (k + need) u →
    (∀ v, ProgramDone p H S base u.mem C mine k (spendValue verdict) (spendStatus verdict) v →
      Served p lib post v) → Served p lib post u

/-- The witness of the input and the data for its signature hash. -/
structure WitnessSpend (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (R : VerifyCall) (table tx cache src : Word) (rows : List StackRow) (ctx : SpendContext) :
    Prop where
  /-- The checker and all objects behind it. -/
  spend : Spending p H S base R.checker table tx cache ctx .witnessV0
  /-- The vector of the witness items. -/
  input : WitnessInput p H S base R.witness src rows
  /-- The items, the first one at the lowest address. -/
  items : rows.map StackRow.bytes = R.items

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {cell table tx cache src : Word} {R : VerifyCall} {rows : List StackRow} {ctx : SpendContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {program : List UInt8} {wrapped : Bool} {n : Nat}

/-- An EvalScript call for version 0 with the same checker and flags. -/
theorem WitnessSpend.eval (h : WitnessSpend p H S base R table tx cache src rows ctx)
    (main : VerifySpend p H S base R table tx cache ctx flags) (E : EvalCall)
    (checker : E.checker = R.checker) (same : E.flags = X86.Eval.Consensus.argument flags)
    (version : E.version = versionWord .witnessV0) :
    EvalSpend p H S base E table tx cache ctx flags .witnessV0 :=
  ⟨checker ▸ h.spend, main.entry, main.entryRead, main.entryOwn, main.entryAway, same, .inr rfl,
    version⟩

/-- The stack of the script has the witness items in reverse order. -/
theorem WitnessSpend.stack (h : WitnessSpend p H S base R table tx cache src rows ctx) :
    stackItems rows = R.items.reverse := congrArg List.reverse h.items

/-- There is one row for each item. -/
theorem WitnessSpend.count (h : WitnessSpend p H S base R table tx cache src rows ctx) :
    rows.length = R.items.length := by rw [← h.items, List.length_map]

/-- P2WPKH. VerifyWitnessProgram has the verdict of the reference rule for
every witness. -/
theorem runs_keyHash (services : Services p H lib S base encode pair)
    (main : VerifySpend p H S base R table tx cache ctx flags)
    (spend : WitnessSpend p H S base R table tx cache src rows ctx)
    (size : program.length = 20) :
    ProgramRuns p H lib S base cell program R.flags R.checker R.witness (24 * 5 + 3)
      (verifyWitnessProgram flags ctx R.items 0 program wrapped) := by
  intro C mine k u post cell' hash flags' checker world entry next
  subst hash
  rw [keyRule_eq size] at next
  refine programKeyHash (cost := 24 * 5) world services.sha size (fun two => ?_) spend.input
    spend.stack entry next
  rw [flags', checker, main.flagsArg]
  exact evalRuns_simple (lib := lib) (checker := R.checker) services (spend.eval main)
    (Spend.keyHashScript_simple size) (items := R.items.reverse) (by rw [two]; decide) 0

/-- P2WSH. VerifyWitnessProgram has the verdict of the reference rule for
every witness whose script is simple. Only a script with the committed hash
matters. -/
theorem runs_scriptHash (services : Services p H lib S base encode pair)
    (main : VerifySpend p H S base R table tx cache ctx flags)
    (spend : WitnessSpend p H S base R table tx cache src rows ctx)
    (size : program.length = 32) (few : R.items.length ≤ 1001)
    (simple : ∀ code, R.items.getLast? = some code → Sha256.sha256 code = program →
      code.length ≤ 10000 ∧ SimpleScript n code) :
    ProgramRuns p H lib S base cell program R.flags R.checker R.witness
      (24 * n + R.items.length + 1) (verifyWitnessProgram flags ctx R.items 0 program wrapped) := by
  intro C mine k u post cell' hash flags' checker world entry next
  subst hash
  rw [scriptRule_eq size] at next
  rw [← spend.count, ← Nat.add_assoc, ← Nat.add_assoc] at entry
  refine programScriptHash (cost := 24 * n) world services.sha services.compare size
    (fun code rest eq same => ?_) spend.input spend.stack entry next
  have last : R.items.getLast? = some code := by
    rw [← List.reverse_reverse R.items, eq, List.reverse_cons, List.getLast?_append]
    rfl
  obtain ⟨short, simple⟩ := simple code last same
  have total := congrArg List.length eq
  rw [List.length_reverse, List.length_cons] at total
  refine ⟨short, ?_⟩
  rw [eq, flags', checker, main.flagsArg]
  exact evalRuns_simple (lib := lib) (checker := R.checker) services (spend.eval main)
    simple (items := rest) (by omega) 0

/-- A program of another size is an error. -/
theorem runs_wrongSize (services : Services p H lib S base encode pair)
    (spend : WitnessSpend p H S base R table tx cache src rows ctx)
    (other : program.length ≠ 20) (other' : program.length ≠ 32) :
    ProgramRuns p H lib S base cell program R.flags R.checker R.witness 0
      (verifyWitnessProgram flags ctx R.items 0 program wrapped) := by
  intro C mine k u post cell' hash flags' checker world entry next
  subst hash
  refine programWrongSize world services.sha spend.input entry other other' ?_
  rwa [verifyWitnessProgram, ite_eq_left rfl, ite_eq_right other', ite_eq_right other] at next

end BtcLean.Impl.ISA.RV64.CoreWitness
