import BtcLean.Impl.ISA.X86.VerifyOverFinish
import BtcLean.Impl.ISA.X86.EvalOverNumber

/-!
  # Rejecting numeric pushes and 202 OP_NOPs in x86-64 VerifyScript

  A positive small integer would leave a true top item. The failed
  interpreter bypasses that test, and the verifier destroys both
  allocations from the push without attempting a template match.

  Checked claims:
  * The verifier returns the selected input's false scriptCheck
    verdict and reports the operation count error when requested.
  * Both original allocations are released before returning.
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

open Eval.Numeric (Both Allocations owned)

/-- The verifier's original program prefix contains the interpreter
failure branch, executable and live at the same load bias. -/
theorem Suffix.failureImage {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
    (h : Suffix p live remaining m bias sp low fs r flags items) :
    FailureImage p live m (bias + coreAMD64VerifyScriptBase) := by
  have fits : 1216 + 43 ≤ verdictCode.size := by decide +kernel
  have eq : region verdictCode 1216 43 = failureCode := by
    rw [verdictCode_eq, failureCode_eq]
    simp only [region, List.toList_toArray, List.drop_zero, List.drop_take, List.take_take]
    rfl
  have code := region_mapped h.text.1 1216 43
  have ex := region_span h.text.2.1 fits
  have keep := region_span (h.image.mono h.subset) fits
  rw [eq] at code ex keep
  exact ⟨code, ex, keep⟩

/-- With an empty unlocking script and a positive small integer
followed by 202 OP_NOPs the linked verifier rejects the spend and
reports status six, in agreement with scriptCheck. -/
theorem returns_numberOverLimit {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate 202 97)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: List.replicate 202 97))
    (inputs : ZeroNopInputs p live m (bias + coreAMD64EvalScriptBase) sp low (r 9) (r 6)
      data (op :: List.replicate 202 97).length)
    (num : PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n)
    (suffix : Suffix p live remaining m bias sp low fs r flags (tx.inputWitness i))
    (heap : PositiveHeap p live remaining response bias sp low fs r f m) :
    ∃ s t buf fresh,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf fresh s t ∧
      Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
      CountFailure
        (fun out => Core.Output.Holds out fresh buf (buf + 1) (Script.ScriptNum.encode n))
        live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523) fresh t ∧
      ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh buf 1 t
        (Returned r remaining m sp low fs ret (BtcLean.Script.scriptCheck flags coins i tx) 6) := by
  rw [Spend.scriptCheck_numberOverLimit flags ordered selected spent sig pk pos bound opcode]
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
  have result := Eval.Numeric.returns_numberOverLimit prog pos bound opcode helpers
    (inputs.forCall locking start) alloc
  rw [entry] at result
  obtain ⟨before, t, buf, fresh, via, _, step, byte, vector, done⟩ := result
  have run := via.append (.tail .refl step)
  have old := suffix.cleanup (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
    ctx stack link path start
  have header := done.header
  rw [start.1.2.2.2.2.2.1] at header
  have item : OneItem p t.mem sp fresh buf 1 :=
    ⟨vector.1.1, vector.1.2.1, singleLimit header, done.item.1.1, done.item.1.2.2⟩
  have away := positiveApart (err := r 9) vector suffix.frame
    (fun nz => (suffix.status nz).mono suffix.subset)
  exact ⟨s, t, buf, fresh, path, run, byte, vector, done,
    finishCount suffix.failureImage path start done old suffix.subset suffix.frame suffix.key.2
      num.depth ctx.status suffix.status item away.1 (fun code ex span => run.mapped code ex span)
      (fun u trace dest => release buf fresh u (run.append trace) byte vector dest)⟩

end BtcLean.Impl.ISA.X86.Verify
