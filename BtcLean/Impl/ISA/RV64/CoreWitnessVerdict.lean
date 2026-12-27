import BtcLean.Impl.ISA.RV64.CoreEvalRunnable
import BtcLean.Impl.ISA.RV64.CoreLaterCode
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
  * For a program of 32 bytes it has the reference verdict if all opcodes of
    the script with the committed hash have a proof.
  * For every other size it reports the wrong length.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (ItemsFit SimpleScript keyRule scriptRule keyRule_eq scriptRule_eq
  witnessResult)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue Reported)
open BtcLean.Script (CheckContext SpendError payToWitnessKeyHashScript verifyWitnessProgramBy)
open BtcLean.Secp256k1 (Point)
open CoreEval (EvalCall EvalSpend Runnable Services evalRuns_simple runnable_simple)
open CoreScriptHash (VerifyCall VerifySpend)
open CoreSpend hiding Linked

/-- For the program `program` of version `version` VerifyWitnessProgram has
the result `verdict` and makes at most `need` requests. The program is inside
P2SH if `wrapped` is true. -/
def ProgramRuns (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell : Word) (version : Nat) (wrapped : Bool) (program : List UInt8)
    (flags checker vec : Word) (need : Nat) (verdict : Except SpendError Unit) : Prop :=
  ∀ {C : ProgramCall} {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop},
    C.cell = cell → C.hash = program → C.flags = flags → C.checker = checker →
    ProgramSetting p H lib S base u.mem C →
    ProgramEntry p H S base C vec mine (k + need) u (word version) →
    u.regs 16 = nestedArg wrapped →
    (∀ v status, Reported verdict status →
      ProgramDone p H S base u.mem C mine k (spendValue verdict) status v →
      Served p lib post v) → Served p lib post u

/-- The witness of the input and the data for its signature hash. Bitcoin Core
prepares the hashes of BIP143 only for a transaction that needs them. So they
are here only if the call runs a version 0 program, which is `zero`, and the
witness is not empty. -/
structure WitnessSpend (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (R : VerifyCall) (table tx cache src : Word) (rows : List StackRow)
    (ctx : CheckContext) (zero : Prop) : Prop where
  /-- The checker and all objects behind it. -/
  spend : zero → R.items ≠ [] → Spending p H lib S base R.checker table tx cache ctx .witnessV0
  /-- The vector of the witness items. -/
  input : WitnessInput p H S base R.witness src rows
  /-- The items, the first one at the lowest address. -/
  items : rows.map StackRow.bytes = R.items

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {cell table tx cache src : Word} {R : VerifyCall} {rows : List StackRow} {ctx : CheckContext}
  {flags : Script.Flags} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {program : List UInt8} {witness : List (List UInt8)} {wrapped : Bool} {n need : Nat}
  {zero : Prop}

/-- An EvalScript call for version 0 with the same checker and flags. -/
theorem WitnessSpend.eval (h : WitnessSpend p H lib S base R table tx cache src rows ctx zero)
    (runs : zero) (some : R.items ≠ [])
    (main : VerifySpend p H lib S base R table tx cache ctx flags) (E : EvalCall)
    (checker : E.checker = R.checker) (same : E.flags = X86.Eval.Consensus.argument flags)
    (version : E.version = versionWord .witnessV0) :
    EvalSpend p H lib S base E table tx cache ctx flags .witnessV0 :=
  ⟨checker ▸ h.spend runs some, main.entry, main.entryRead, main.entryOwn, main.entryAway,
    main.timelocks, same, .inr rfl, version⟩

/-- The stack of the script has the witness items in reverse order. -/
theorem WitnessSpend.stack (h : WitnessSpend p H lib S base R table tx cache src rows ctx zero) :
    stackItems rows = R.items.reverse := congrArg List.reverse h.items

/-- There is one row for each item. -/
theorem WitnessSpend.count (h : WitnessSpend p H lib S base R table tx cache src rows ctx zero) :
    rows.length = R.items.length := by rw [← h.items, List.length_map]

/-- P2WPKH. VerifyWitnessProgram has the verdict of the reference rule for
every witness. -/
theorem runs_keyHash (services : Services p H lib S base encode pair)
    (main : VerifySpend p H lib S base R table tx cache ctx flags)
    (spend : WitnessSpend p H lib S base R table tx cache src rows ctx zero) (version : zero)
    (size : program.length = 20) :
    ProgramRuns p H lib S base cell 0 wrapped program R.flags R.checker R.witness
      (24 * 5 + witnessUnits R.items)
      (verifyWitnessProgramBy flags ctx R.items 0 program wrapped) := by
  intro C mine k u post cell' hash flags' checker world entry _ next
  subst hash
  rw [keyRule_eq size] at next
  replace next := fun v => next v _ fun _ _ => rfl
  rw [← spend.items, ← stackUnits_items, ← Nat.add_assoc] at entry
  refine programKeyHash (cost := 24 * 5) world services.sha size (fun two => ?_) spend.input
    spend.stack entry next
  rw [flags', checker, main.flagsArg]
  exact fun {_ _ _ _ _ _ _ _ _} => CoreEval.EvalRuns.more (evalRuns_simple (lib := lib)
    (checker := R.checker) services (spend.eval version (fun empty => by simp [empty] at two) main)
    (Spend.keyHashScript_simple size) (items := R.items.reverse) (by rw [two]; decide) 0)
    (by rw [two, wide_zero (by decide), Nat.add_zero])

/-- If the last witness item has the committed hash, it is a script that
EvalScript runs like the reference on the other items. It needs at most `need`
storage requests. -/
def ScriptRuns (long : Prop) (flags : Script.Flags) (ctx : CheckContext)
    (witness : List (List UInt8)) (program : List UInt8) (need : Nat) : Prop :=
  ∀ init code, witness = init ++ [code] → Sha256.sha256 code = program →
    ItemsFit init → Runnable long .witnessV0 flags ctx need code init.reverse

/-- Simple scripts are such scripts. -/
theorem ScriptRuns.simple {long : Prop} (known : ∀ code, witness.getLast? = some code →
      Sha256.sha256 code = program → SimpleScript n code) :
    ScriptRuns long flags ctx witness program (24 * n) := by
  rintro init code rfl same
  exact fun _ => runnable_simple (known code (by simp) same)

/-- P2WSH. VerifyWitnessProgram has the verdict of the reference rule for
every witness whose script has only opcodes with a proof. Only a script with
the committed hash matters. -/
theorem runs_scriptHash (services : Services p H lib S base encode pair)
    (main : VerifySpend p H lib S base R table tx cache ctx flags)
    (spend : WitnessSpend p H lib S base R table tx cache src rows ctx zero) (version : zero)
    (size : program.length = 32)
    (known : ScriptRuns (Throws p H lib S base) flags ctx R.items program need) :
    ProgramRuns p H lib S base cell 0 wrapped program R.flags R.checker R.witness
      (need + wide R.items.length + witnessUnits R.items)
      (verifyWitnessProgramBy flags ctx R.items 0 program wrapped) := by
  intro C mine k u post cell' hash flags' checker world entry _ next
  subst hash
  rw [scriptRule_eq size] at next
  replace next := fun v => next v _ fun _ _ => rfl
  rw [← spend.items, ← stackUnits_items, ← Nat.add_assoc] at entry
  refine programScriptHash (cost := need + wide (rows.map StackRow.bytes).length) world
    services.sha services.compare size (fun code rest eq same fit => ?_) spend.input spend.stack
    entry next
  have items : R.items = rest.reverse ++ [code] := by
    rw [← List.reverse_reverse R.items, eq, List.reverse_cons]
  have runs := known rest.reverse code items same fun item mem =>
    fit item (List.mem_reverse.mp mem)
  rw [List.reverse_reverse] at runs
  have total := congrArg List.length items
  rw [List.length_append, List.length_reverse, List.length_singleton] at total
  have count := spend.count
  have few := spend.input.items.few
  rw [eq, flags', checker, main.flagsArg]
  exact fun {_ _ _ _ _ _ _ _ _} => CoreEval.EvalRuns.more (runs.runs (checker := R.checker) services
    (spend.eval version (fun empty => by simp [empty] at total) main) (by omega))
    (Nat.add_le_add_left (wide_mono (by rw [List.length_map]; omega)) need)

/-- A program of another size is an error. -/
theorem runs_wrongSize (services : Services p H lib S base encode pair)
    (spend : WitnessSpend p H lib S base R table tx cache src rows ctx zero)
    (other : program.length ≠ 20) (other' : program.length ≠ 32) :
    ProgramRuns p H lib S base cell 0 wrapped program R.flags R.checker R.witness 0
      (verifyWitnessProgramBy flags ctx R.items 0 program wrapped) := by
  intro C mine k u post cell' hash flags' checker world entry _ next
  subst hash
  refine programWrongSize world services.sha spend.input entry other other' ?_
  rw [verifyWitnessProgramBy, ite_eq_left rfl, ite_eq_right other', ite_eq_right other] at next
  exact fun v => next v _ fun _ _ => rfl

end BtcLean.Impl.ISA.RV64.CoreWitness
