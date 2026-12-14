import BtcLean.Impl.ISA.X86.EvalNumberSuffix
import BtcLean.Impl.ISA.X86.VerifyNumberCalls
import BtcLean.Impl.ISA.X86.VerifyNumberFinish
import BtcLean.Impl.ISA.X86.VerifyZeroNops
import BtcLean.Impl.ISA.Spend.NumberSuffix

/-!
  # Positive constants followed by OP_NOPs at the x86-64 VerifyScript entry

  The selected input has empty scriptSig. Its locking script pushes
  one positive small integer before the optional suffix. SIGPUSHONLY
  and CLEANSTACK are off, and witness verification requires P2SH.

  Checked claims:
  * Both interpreters return through their linked calls.
  * Two allocation requests and two releases suffice for every
    suffix length from zero through 201.
  * The verifier returns the selected input's Script verdict, restores
    the caller and reports zero or unexpected witness when requested.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Allocations Success Both Effects)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}

/-- For OP_1 through OP_16 and at most 201 OP_NOPs, the linked
verifier returns the result of scriptCheck and the corresponding
optional status after releasing both original allocations. -/
theorem returns_numberSuffix {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97)
    (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: List.replicate count 97))
    (inputs : ZeroNopInputs p live m (bias + coreAMD64EvalScriptBase) sp low (r 9) (r 6)
      data (op :: List.replicate count 97).length)
    (num : PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (suffix : Suffix p live remaining m bias sp low fs r flags (tx.inputWitness i))
    (heap : PositiveHeap p live remaining response bias sp low fs r f m) :
    let ok := BtcLean.Script.scriptCheck flags coins i tx
    ∃ s t u buf fresh,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf fresh s t ∧
      Success p live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523)
        n buf fresh t ∧
      CheckedTrace p t u ∧
      ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh buf 1 u
        (Returned r remaining m sp low fs ret ok (finalCode ok)) := by
  rw [Spend.scriptCheck_numberSuffix flags ordered selected spent sig pk limit pos bound opcode]
  have legacy (enabled empty : Bool) : (!(enabled && !empty)) = (!enabled || empty) := by
    cases enabled <;> cases empty <;> rfl
  rw [legacy]
  obtain ⟨_, s, path, start⟩ := reachPk (f := f) ctx warm stack off unlock
  have prog := locking.program ctx path start
  have helpers := num.positive ctx suffix.frame
    (fun nz => (suffix.status nz).mono suffix.subset) path start
  obtain ⟨runtime, release⟩ := heap s path start.1
  have pc := start.1.1
  rw [eval_location] at pc
  have entry : (⟨bias + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, fs⟩ : State) = s := by
    rw [← pc, ← start.1.2.1]
  have alloc : Allocations p live response (bias + coreAMD64EvalScriptBase) low
      ⟨bias + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, fs⟩ := by
    rw [entry]
    exact runtime
  have result := Eval.Numeric.returns_numberSuffix limit prog pos bound opcode helpers
    (inputs.forCall locking start) alloc
  rw [entry] at result
  obtain ⟨before, t, buf, fresh, via, _, step, done⟩ := result
  have run := via.append (.tail .refl step)
  have ⟨_, _, _, _, _, _, _, _, effects⟩ := done
  have tests := suffix.numberChecks (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
    ctx locking inputs.script.1 inputs.script.2 inputs.bytes limit pos bound opcode
    path start run effects
  obtain ⟨u, trace, cleanup⟩ :=
    suffix.finishNumber (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
      ctx stack link pos bound helpers.depth path start run done tests release
  exact ⟨s, t, u, buf, fresh, path, run, done, trace, cleanup⟩

end BtcLean.Impl.ISA.X86.Verify
