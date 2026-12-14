import BtcLean.Impl.ISA.RV64.VerifyNumeric
import BtcLean.Impl.ISA.RV64.VerifyFromPk

/-!
  # The RV64 VerifyScript return for a positive constant

  The unlocking script is empty. A single OP_1 through OP_16 in the
  locking script puts a true item on the main stack. Witness enforcement
  can still reject the spend. Only the resolved fills, allocations and
  matching releases cross the runtime boundary.

  Checked claims:
  * The actual verifier calls both interpreters and returns the selected
    input's Script verdict, with status zero or 42 when requested.
  * It restores the caller's saved registers and preserves every protected
    read of the original entry memory.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Allocations Success Both)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop : Word} {n : Nat} {op : UInt8}
  {live remaining : Word → Prop} {response : State → Option State}

/-- After the four resolved fills, the heap answers the two allocation
requests at the reached interpreter call and releases the same storage
at the verifier's cleanup. -/
def PositiveHeap (p : Permissions) (live remaining : Word → Prop) (fn : Word)
    (response : State → Option State) (bias sp low guard : Word) (r : Nat → Word)
    (m : Memory) : Prop :=
  ∀ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s →
    EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s →
    Allocations p live response (bias + coreRV64EvalScriptBase) low s ∧
    ReleasePair p live remaining response (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low s

/-- The verifier returns to its caller with the Boolean result, optional
status and original bytes outside the reserved frames and status word
that the caller kept live through cleanup. -/
def Returned (r : Nat → Word) (remaining : Word → Prop) (m : Memory) (sp low : Word)
    (ok : Bool) (code : Word) (out : State) : Prop :=
  out.pc = r 1 ∧ GetOp.Restored r out.regs ∧ out.regs 10 = (if ok then 1 else 0) ∧
    (r 15 ≠ 0 → (readLE out.mem (r 15) 4).truncate 32 = code.truncate 32) ∧
    ∀ a k, Protected remaining sp low (r 15) a k → readLE out.mem a k = readLE m a k

/-- The verifier suffix and the memory preserved up to the second
call give the original caller a framed result for the selected verdict. -/
theorem FromPk.returnedProtected {s : State} {ok : Bool}
    (runPk : FromPk p live remaining response (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard r n s ok)
    (path : Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (preserved : ∀ a k, Protected remaining sp low (r 15) a k → readLE s.mem a k = readLE m a k)
    (subset : ∀ a, remaining a → live a) :
    ∃ s t u buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      CheckedTrace p t u ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 u
        (Returned r remaining m sp low ok (finalCode ok)) := by
  obtain ⟨t, u, buf, fresh, run, done, trace, _, start, mid, back, clean, dest, payload,
      free, before, out, tail, ret, step, last, routed, pc, restored, value, status, kept⟩ :=
    runPk
  refine ⟨s, t, u, buf, fresh, path, run, done, trace, start, mid, back, clean, dest, payload,
    free, before, out, tail, ret, step, pc, restored, value, status, ?_⟩
  intro a k safe
  have prior := positiveRead call done (a := a) (k := k) ⟨safe.1.mono subset, safe.2⟩
  rw [kept.read safe.1, ← preserved _ _ safe, ← prior,
    ← routed.2.2.1 _ _ safe.2.2.clear safe.2.2.templates]
  by_cases absent : r 15 = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (safe.2.2.2.2 absent).read_store]

/-- A prefix that preserves all reads outside the two main frames
and the status word also preserves every protected caller read. -/
theorem FromPk.returned {s : State} {ok : Bool}
    (runPk : FromPk p live remaining response (bias + coreRV64VerifyScriptBase)
      (bias + coreRV64EvalScriptBase) sp low (templateLow sp) guard r n s ok)
    (path : Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (preserved : Preserved sp (r 15) m s.mem) (subset : ∀ a, remaining a → live a) :
    ∃ s t u buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      CheckedTrace p t u ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 u
        (Returned r remaining m sp low ok (finalCode ok)) := by
  exact runPk.returnedProtected path call (fun a k safe => preserved a k safe.2.2) subset

/-- On an empty unlocking script and one positive small-integer opcode,
the linked verifier returns the selected input's Script verdict. It
reports success or an unexpected witness and restores its caller. -/
theorem returns_positive {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = [op])
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1) (off : r 13 &&& 32 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop [op])
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (suffix : Suffix p live remaining m bias sp low guard r flags (tx.inputWitness i))
    (heap : PositiveHeap p live remaining fn response bias sp low guard r m) :
    let ok := BtcLean.Script.scriptCheck flags coins i tx
    ∃ s t u buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      CheckedTrace p t u ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 u
        (Returned r remaining m sp low ok (finalCode ok)) := by
  obtain ⟨s, path, call, ptr, bit, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have prog := locking.program loaded frames env call intact.1
  have helpers := num.positive env call intact
  have resume := suffix.continuation loaded frames env locking stack link ptr bit intact
  obtain ⟨alloc, release⟩ := heap s path call
  exact (fromPositivePk ordered selected spent sig pk pos bound opcode call prog helpers resume
    alloc release).returned path call intact.1 suffix.subset

end BtcLean.Impl.ISA.RV64.Verify
