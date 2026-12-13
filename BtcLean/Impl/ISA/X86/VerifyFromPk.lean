import BtcLean.Impl.ISA.X86.VerifyContinuation
import BtcLean.Impl.ISA.Spend.Constants

/-!
  # The x86-64 verdict from the locking script interpreter call

  This starts at the second EvalScript entry. The unlocking script
  is empty and the selected coin has a single OP_1 through OP_16.
  The caller state, saved flag and witness view must already be in
  place. The proof executes the interpreter and the verifier suffix.

  Checked claims:
  * Two allocation requests and their two releases are the only
    external transitions up to the original caller's return.
  * The verifier returns the independent per-input Script verdict
    and writes the corresponding optional status.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Positive Allocations Success Both owned)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {s : State}
  {bias sp low fs canary ret ptr data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat} {op : UInt8}

/-- After the two allocation calls, the runtime releases their actual
results at the verifier's reached destructor entry. The contract makes
no assertion about the verdict or error word. Only the remaining live
bytes need protection after returning from the interpreter. -/
def ReleasePair (p : Permissions) (live remaining : Word → Prop) (response : State → Option State)
    (base eval sp low : Word) (s : State) : Prop :=
  ∀ buf fresh start, Both p live response (eval + 1094) low buf fresh s start →
    Number.Allocation live p buf → StackMove.Allocation (owned live buf) p fresh →
    start.pc = base + 750 → Releases p remaining response base sp fresh buf 1 start

/-- From the locking interpreter entry the two allocations lead to the
successful push. The actual verifier stack test and final return have
no further external calls except the corresponding releases. -/
def FromPk (p : Permissions) (live remaining : Word → Prop) (response : State → Option State)
    (base eval sp low fs ret : Word) (r : Nat → Word) (n : Nat) (s : State) (ok : Bool) : Prop :=
  ∃ t u buf fresh,
    Both p live response (eval + 1094) low buf fresh s t ∧
    Success p live s.regs s.mem low sp fs (r 9) (base + 523) n buf fresh t ∧
    CheckedTrace p t u ∧ TopChoice base sp fs (r 9) fresh (fresh + 24) t.mem true u ∧
    ThroughCleanup p remaining response base sp fresh buf 1 u
      (Decided r remaining t.mem sp fs ret (finalCode ok) ok)

/-- For a selected coin with one positive small-integer opcode and an
empty unlocking script, the second interpreter succeeds. The verifier
returns the verdict of scriptCheck for that transaction input. -/
theorem fromPositivePk {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s)
    (prog : Eval.Program p s.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 523) s.regs data stop [op])
    (env : Positive p live s.mem s.regs (bias + coreAMD64EvalScriptBase) sp low
      fs (r 9) canary n)
    (resume : Continuation p live remaining (bias + coreAMD64VerifyScriptBase)
      sp low fs canary ret ptr r flags.p2sh flags.witness (tx.inputWitness i).isEmpty s.mem)
    (runtime : Allocations p live response (bias + coreAMD64EvalScriptBase) low s)
    (release : ReleasePair p live remaining response (bias + coreAMD64VerifyScriptBase)
      (bias + coreAMD64EvalScriptBase) sp low s) :
    FromPk p live remaining response (bias + coreAMD64VerifyScriptBase)
      (bias + coreAMD64EvalScriptBase) sp low fs ret r n s
      (BtcLean.Script.scriptCheck flags coins i tx) := by
  rw [Spend.scriptCheck_positive flags ordered selected spent sig pk pos bound opcode]
  have legacy (enabled empty : Bool) : (!(enabled && !empty)) = (!enabled || empty) := by
    cases enabled <;> cases empty <;> rfl
  rw [legacy]
  obtain ⟨mapped, ex, reserve⟩ := truthPrefix resume.tests.text resume.image
  obtain ⟨t, u, buf, fresh, run, done, path, choice⟩ :=
    runPositive call prog pos bound opcode env runtime resume.tests.read
      resume.tests.write mapped ex reserve
  refine ⟨t, u, buf, fresh, run, done, path, choice,
    resume.finish call run env.depth done choice ?_⟩
  intro start trace dest
  obtain ⟨_, _, _, _, byte, stack, _⟩ := done
  exact release buf fresh start (run.append (path.trans trace)) byte stack dest

end BtcLean.Impl.ISA.X86.Verify
