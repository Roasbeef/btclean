import BtcLean.Impl.ISA.X86.VerifyOverFinish
import BtcLean.Impl.ISA.X86.EvalOverZero

/-!
  # Rejecting OP_0 and 202 OP_NOPs at the x86-64 verifier entry

  The unlocking script is empty, and the verifier passes the
  selected coin's locking script to its second interpreter call.
  That call fails before the verifier can test the empty item.

  Checked claims:
  * With SIGPUSHONLY and MINIMALDATA off, the interpreter's count
    error agrees with scriptCheck for any witness.
  * The verifier releases its single allocation and returns false
    with the original caller and status six when requested.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open VectorFrame (zeroAdd)
open Eval (CountFailure countError)
open Eval.Numeric (Effects)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary ret err data stop fresh buf cap : Word} {s t u : State}
  {live remaining : Word → Prop} {holds : Memory → Prop} {response : State → Option State}
  {op : UInt8} {n : Nat}

/-- With empty scriptSig and OP_0 followed by 202 OP_NOPs, the
linked verifier rejects the spend with the operation count error.
Its Boolean agrees with scriptCheck on the selected input. -/
theorem returns_zeroOverLimit {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = 0 :: List.replicate 202 97)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (0 :: List.replicate 202 97))
    (inputs : ZeroNopInputs p live m (bias + coreAMD64EvalScriptBase) sp low (r 9) (r 6)
      data (0 :: List.replicate 202 97 : List UInt8).length)
    (zero : Zero p live remaining m bias sp low fs canary r)
    (image : FailureImage p live m (bias + coreAMD64VerifyScriptBase))
    (heap : ZeroHeap p live remaining response bias sp low fs r f m) :
    ∃ s t fresh,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      Eval.Copy.Via p live response (bias + coreAMD64EvalScriptBase + 1094) low fresh s t ∧
      StackMove.Allocation live p fresh ∧
      CountFailure (fun out => Core.Output.Header out fresh 0 0 0)
        live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523) fresh t ∧
      ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh 0 0 t
        (Returned r remaining m sp low fs ret (BtcLean.Script.scriptCheck flags coins i tx) 6) := by
  rw [Spend.scriptCheck_zeroOverLimit flags ordered selected spent sig pk]
  obtain ⟨_, s, path, start⟩ := reachPk (f := f) ctx warm stack off unlock
  obtain ⟨alloc, release⟩ := heap s path start.1
  obtain ⟨prog, minimalData, reserved, copy, empty, separate, runtime, entry⟩ :=
    zero.arguments (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
      ctx minimal locking path start alloc
  have result := Eval.Copy.returns_zeroOverLimit prog minimalData reserved copy empty separate
    (inputs.forCall locking start) runtime
  rw [entry] at result
  obtain ⟨before, t, fresh, run, _, step, vector, done⟩ := result
  have via := run.append (.tail .refl step)
  have old := zero.cleanup (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
    ctx stack link path start
  have header := done.header
  rw [start.1.2.2.2.2.2.1] at header
  have item : OneItem p t.mem sp fresh 0 0 :=
    ⟨vector.1.1, vector.1.2.1, singleLimit header, done.item.1, done.item.2.2⟩
  have away : Outside sp (r 9) fresh 24 :=
    ⟨by simpa using (vector.apart (zero.frame.field 0 2632 (by decide))).flip,
      fun nz => (vector.apart ((zero.status nz).mono zero.subset)).flip⟩
  refine ⟨s, t, fresh, path, via, vector, done,
    finishCount image path start done old zero.subset zero.frame zero.copy.key.2.2.2.1
      zero.copy.depth ctx.status zero.status item away (fun code ex span => via.mapped code ex span)
      ?_⟩
  intro u trace _
  constructor
  · intro call request
    exact absurd rfl request.2.2.2.2.2
  intro mid payload addr
  rw [Payload, ite_eq_left rfl] at payload
  exact release fresh mid (via.append (trace.trans payload)) vector addr

end BtcLean.Impl.ISA.X86.Verify
