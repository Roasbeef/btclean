import BtcLean.Impl.ISA.X86.InterpreterEvalNumber

/-!
  # Scripts that x86-64 EvalScript runs like the reference

  The proof of EvalScript needs a proof for each opcode of the script and a
  bound on the storage requests. If the reference stops at a number that is
  too long, it also needs the assumption about the C++ exception runtime. One
  condition collects them, so callers do not depend on the set of proved
  opcodes.

  Checked claims:
  * EvalScript agrees with the reference on every such script.
  * Every script of the single-key templates is one.
  * If all opcodes have a proof, every script is one. The exception runtime
    is needed only if the reference stops at a number that is too long.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (Budgeted SimpleOpcode SimpleScript)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion SpendContext)
open BtcLean.Secp256k1 (Point)

/-- The library has a C++ exception runtime, and the exception tables are in
memory. -/
def Throws (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) : Prop := ∃ F : Flight H, Throwing p H F lib S base

/-- Every opcode of the script has a proof, and `need` storage requests are
enough. If the reference stops at a number that is too long, `long` holds and
the requests are enough for every opcode. -/
def Runnable (long : Prop) (version : SigVersion) (flags : Script.Flags) (ctx : SpendContext)
    (need : Nat) (code : List UInt8) (stack : List (List UInt8)) : Prop :=
  ∃ (P : UInt8 → Prop) (cost : UInt8 → Nat), (∀ op, P op → EcdsaRuns (cost op) op) ∧
    Budgeted P cost need code ∧
    (Script.eval flags version (ctx.signatureChecker none none) 0 code stack =
      .error .invalidNumber → long ∧ 403 * code.length ≤ need)

variable {long : Prop} {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base : Memory} {fs exec out table tx cache checker : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k cap need larger n : Nat} {rows : List StackRow} {u : State}
  {post : State → Prop} {ctx : SpendContext} {flags : Script.Flags} {version : SigVersion}
  {code : List UInt8} {stack : List (List UInt8)} {encode : Point → Vector UInt8 64}
  {pair : Nat → Nat → Vector UInt8 64}

/-- Scripts of the single-key templates need at most 23 requests for each
token. -/
theorem runnable_simple (simple : SimpleScript n code)
    (ecdsa : version = .base ∨ version = .witnessV0 := by first | exact .inl rfl | exact .inr rfl) :
    Runnable long version flags ctx (23 * n) code stack :=
  ⟨SimpleOpcode, fun _ => 22, fun _ => simpleRuns, simple.budgeted,
    fun bad => absurd bad (Spend.eval_ne_invalidNumber
      (by rcases ecdsa with eq | eq <;> rw [eq] <;> rfl)
      (fun _ => SimpleOpcode.not_readsNumber) simple.budgeted)⟩

/-- Every opcode has a proof, so only the numbers are left to check. -/
theorem runnable_all
    (numbers : Script.eval flags version (ctx.signatureChecker none none) 0 code stack =
      .error .invalidNumber → long) :
    Runnable long version flags ctx (403 * code.length) code stack :=
  ⟨fun _ => True, fun _ => 402, fun op _ => everyRuns op, .uniform (fun _ => trivial) code,
    fun bad => ⟨numbers bad, le_rfl⟩⟩

/-- A larger bound on the storage requests is also a bound. -/
theorem Runnable.more (runs : Runnable long version flags ctx need code stack)
    (le : need ≤ larger) : Runnable long version flags ctx larger code stack :=
  have ⟨P, cost, each, covered, fine⟩ := runs
  ⟨P, cost, each, covered.more _ le, fun bad => (fine bad).imp_right (·.trans le)⟩

/-- EvalScript has the result of the reference interpreter. -/
theorem evalRunnable (services : Services p H lib S base encode pair)
    (caller : EvalCaller p H lib S base u.mem fs E)
    (spend : EvalSpend p H S base E table tx cache ctx flags version)
    (entry : EvalEntry p H S base fs E exec out cap rows mine (k + need) u)
    (runs : Runnable (Throws p H lib S base) version flags ctx need E.code (stackItems rows))
    (few : rows.length ≤ 1100)
    (next : ∀ v out cap rows', EvalDone p H S base u.mem fs E mine k
      (Script.eval flags version (ctx.signatureChecker none none) 0 E.code (stackItems rows))
      out cap rows' v → Served p lib post v) : Served p lib post u := by
  obtain ⟨P, cost, each, covered, numbers⟩ := runs
  by_cases bad : Script.eval flags version (ctx.signatureChecker none none) 0 E.code
      (stackItems rows) = .error .invalidNumber
  · obtain ⟨⟨F, throwing⟩, le⟩ := numbers bad
    refine evalEvery throwing services caller spend
      { entry with work := HeapWork.fewer (n := need - 403 * E.code.length) ?_ } few next
    rw [show k + 403 * E.code.length + (need - 403 * E.code.length) = k + need by omega]
    exact entry.work
  · exact evalScript each services caller spend entry covered few bad next

/-- So has every call with this script and this stack. -/
theorem Runnable.runs
    (runs : Runnable (Throws p H lib S base) version flags ctx need code stack)
    (services : Services p H lib S base encode pair)
    (spend : ∀ E : EvalCall, E.checker = checker → E.flags = Eval.Consensus.argument flags →
      E.version = versionWord version → EvalSpend p H S base E table tx cache ctx flags version)
    (few : stack.length ≤ 1100) :
    EvalRuns p H lib S base fs (Eval.Consensus.argument flags) checker (versionWord version) code
      stack need (Script.eval flags version (ctx.signatureChecker none none) 0 code stack) := by
  intro E exec out cap rows mine k u post caller same flags' checker' version' items entry next
  subst same items
  exact evalRunnable services caller (spend E checker' flags' version') entry runs
    (by rwa [stackItems_length] at few) next

end BtcLean.Impl.ISA.X86.Interpreter
