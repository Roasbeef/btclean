import BtcLean.Impl.ISA.X86.VerifyNumeric

/-!
  # Positive small integers at the linked x86-64 VerifyScript entry

  The unlocking script is empty and the selected coin has a single
  OP_1 through OP_16. With SIGPUSHONLY and CLEANSTACK off and witness
  implying P2SH, a nonempty unexpected witness can still reject the
  spend. The verifier computes the verdict before releasing the item.

  Checked claims:
  * Both interpreter calls return through the actual verifier links.
  * The only external responses are two allocations and their releases.
  * The final Boolean agrees with scriptCheck for the selected input.
  * The caller regains its stack, saved registers, FS and protected
    reads. An optional status field contains zero or 42.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Allocations Both Success)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop : Word} {n : Nat} {op : UInt8}
  {live remaining : Word → Prop} {response : State → Option State}

/-- At the reached interpreter entry the runtime answers the two
allocation requests and the matching delete requests. -/
def PositiveHeap (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (bias sp low fs : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) : Prop :=
  ∀ s, CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s →
    EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s →
    Allocations p live response (bias + coreAMD64EvalScriptBase) low s ∧
    ReleasePair p live remaining response (bias + coreAMD64VerifyScriptBase)
      (bias + coreAMD64EvalScriptBase) sp low s

/-- The verifier returns the computed Boolean and optional status,
restores the caller and preserves all still-live reads outside the
helper frame, verifier frame and status output. -/
def Returned (r : Nat → Word) (remaining : Word → Prop) (m : Memory)
    (sp low fs ret : Word) (ok : Bool) (code : Word) (out : State) : Prop :=
  out.pc = ret ∧ out.fsBase = fs ∧ GetOp.Restored r out.regs ∧ out.regs 0 = answer ok ∧
    (r 9 ≠ 0 → (readLE out.mem (r 9) 4).truncate 32 = code.truncate 32) ∧
    ∀ a k, Protected remaining low sp (r 9) a k → readLE out.mem a k = readLE m a k

/-- For an empty unlocking script and a single OP_1 through OP_16,
the linked verifier returns the selected input's scriptCheck verdict.
The status is success or unexpected witness and the caller is restored. -/
theorem returns_positive {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop [op])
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
  obtain ⟨_, s, path, start⟩ := reachPk (f := f) ctx warm stack off unlock
  have prog := locking.program ctx path start
  have helpers := num.positive ctx suffix.frame
    (fun nz => (suffix.status nz).mono suffix.subset) path start
  have resume := suffix.continuation (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
    ctx stack link locking path start
  obtain ⟨alloc, release⟩ := heap s path start.1
  obtain ⟨t, u, buf, fresh, run, done, trace, _, enter, mid, back, clean, dest, payload,
      free, before, out, tail, stop, step, pc, thread, restored, value, status, kept⟩ :=
    fromPositivePk ordered selected spent sig pk pos bound opcode start.1 prog helpers resume
      alloc release
  refine ⟨s, t, u, buf, fresh, path, run, done, trace, enter, mid, back, clean, dest, payload,
    free, before, out, tail, stop, step, pc, thread, restored, value, status, ?_⟩
  intro a k safe
  obtain ⟨_, _, _, _, _, _, _, _, effects⟩ := done
  have prior := lockingRead start.1 effects (a := a) (j := k)
    ⟨safe.1.mono suffix.subset, safe.2⟩
  exact (kept a k safe.1 safe.2.2).trans (prior.trans (start.2.1 a k safe.2.2))

end BtcLean.Impl.ISA.X86.Verify
