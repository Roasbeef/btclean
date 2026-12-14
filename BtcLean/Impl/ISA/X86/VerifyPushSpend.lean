import BtcLean.Impl.ISA.X86.VerifyPushEntry

/-!
  # A single nonempty data push in the x86-64 verifier

  The selected input has an empty unlocking script. The locking
  script consists of one complete direct or prefixed push of 1 to
  520 bytes. SIGPUSHONLY, MINIMALDATA and CLEANSTACK are off.

  Checked claims:
  * The linked path includes both interpreter calls, all three allocations,
  *   the length-dependent copy and the three matching releases.
  * The return agrees with scriptCheck and restores the caller.
  * A false item reports status two, even with unexpected witness data.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8} {ptr move a base : Word} {bytes : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

/-- From the second interpreter entry, the runtime must answer
the actual allocations and the corresponding release requests. -/
def PushHeap (p : Permissions) (live remaining : Word → Prop) (response : State → Option State)
    (bias move sp low fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (n : Nat) : Prop :=
  let eval := bias + coreAMD64EvalScriptBase
  let base := bias + coreAMD64VerifyScriptBase
  ∀ s, CheckedTrace p ⟨base, r, f, m, fs⟩ s → EvalCall base sp fs r 523 (r 6) 2304 s →
    Eval.Payload.Runtime p live response eval sp low s ∧
    Eval.Payload.Allocations p live response eval sp low n s ∧
    Eval.Payload.Cleanup p live response eval move sp low n s ∧
    ∀ buf fresh ptr back start,
      Eval.Payload.Calls p live response eval move sp low buf fresh ptr n s back →
      StackMove.Allocation live p fresh →
      StackCopy.DataAllocation (StackCopy.withHeader live fresh) p ptr n →
      CheckedTrace p back start → start.pc = base + 750 →
      Releases p remaining response base sp fresh ptr (word n) start

/-- With an empty unlocking script and a locking script containing
one nonempty data push, the pinned verifier returns scriptCheck.
When requested, it writes status two for false data, 42 for unexpected
witness on true data, and zero on success. -/
theorem returns_payload {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 &&& 32 = 0)
    (minimal : (r 1).truncate 32 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 9) (r 7))
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: tail))
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (read : UserSpan p.readable data (op :: tail).length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (copy : Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094) sp low
      (sp + 1984) fs canary)
    (image : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size)
    (suffix : Suffix p live remaining m bias sp low fs r flags (tx.inputWitness i))
    (lib : PushLibrary p live response bias move sp low (r 9) m token.data.length)
    (heap : PushHeap p live remaining response bias move sp low fs r f m token.data.length) :
    let ok := Script.scriptCheck flags coins i tx
    ∃ s t u buf fresh ptr,
      CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
      Pushed p live response bias move sp low fs (r 9) buf fresh ptr token.data s t ∧
      CheckedTrace p t u ∧
      ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh ptr
        (word token.data.length) u
        (Returned r remaining m sp low fs ret ok
          (pushStatus (Script.castToBool token.data) ok)) := by
  have small := Spend.payloadLength parse bound
  rw [Spend.scriptCheck_payload flags ordered selected spent sig pk parse small pos bound]
  have legacy (enabled empty : Bool) : (!(enabled && !empty)) = (!enabled || empty) := by
    cases enabled <;> cases empty <;> rfl
  rw [legacy]
  obtain ⟨_, s, path, start⟩ := reachPk (f := f) ctx warm stack off unlock
  obtain ⟨prog, env, nulls, apart, policy, entry⟩ :=
    (suffix.copyInputs copy image).pushInputs ctx minimal locking span gap read reader path start
  obtain ⟨runtime, alloc, cleanup, release⟩ := heap s path start.1
  have result := Eval.Payload.returns_single (f := s.flags) prog env nulls apart small policy
    parse pos bound (by rw [entry]; exact runtime) (by rw [entry]; exact alloc)
    (lib.after path start) (by rw [entry]; exact cleanup)
  rw [entry] at result
  obtain ⟨buf, fresh, ptr, back, calls, header, storage, last, t, trace, retOp, step, done⟩ :=
    result
  have run : Pushed p live response bias move sp low fs (r 9) buf fresh ptr token.data s t :=
    ⟨⟨back, last, calls, trace, retOp, step⟩, header, storage, done⟩
  have tests := suffix.pushChecks (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
    ctx locking span gap read parse pos bound path start run copy.write
  obtain ⟨u, choose, final⟩ :=
    suffix.finishPush (s := ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩)
      ctx stack link bound copy.depth copy.write path start run tests
      (fun k reach addr => release buf fresh ptr back k calls header storage
        ((trace.tail step).trans reach) addr)
  exact ⟨s, t, u, buf, fresh, ptr, path, run, choose, final⟩

end BtcLean.Impl.ISA.X86.Verify
