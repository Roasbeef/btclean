import BtcLean.Impl.ISA.X86.VerifyStackExcessFinish

/-!
  # The x86-64 locking interpreter at excess depth

  VerifyScript and EvalScript share one responder at the reached
  calls. The last interpreter item causes a stack error, before any
  truth scan or witness branch in the verifier.

  Checked claims:
  * The interpreter returns all 1,001 payloads and the independent stack-size error.
  * The destructor contract applies to this returned stack.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m out : Memory}
  {base sp fs canary ret array slot ptr : Word} {ok : Bool} {capacity : Nat}
  {live keep : Word → Prop} {response : State → Option State} {s t : State}
  {items rest : Items} {bytes : List UInt8} {f : Flags}
  {remaining : Word → Prop} {low code err witness : Word}

open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Payload

variable {bias data stop move : Word} {tokens : List Script.Token}
  {op : UInt8} {tail : List UInt8} {flags : Script.Flags} {wit : List (List UInt8)} {u : State}


/-- The initial interpreter entry leads through all 1,001 additions,
the reader release and the false return to the verifier. -/
def ExcessPushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs err data stop : Word) (program : List UInt8)
    (array : Word) (capacity : Nat) (items : Items) (tokens : List Script.Token)
    (s t : State) : Prop :=
  (∃ back before, Excess.Reached p live response bias move sp low fs data stop program
      s array capacity items stop [] back ∧
    CheckedTrace p back before ∧ firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before t) ∧
  items.map Prod.snd = tokens.map Script.Token.data ∧
  Excess.Failed p live s.regs sp low fs err (bias + coreAMD64VerifyScriptBase + 523)
    array capacity items stop s.mem t

/-- The actual interpreter stack and false return correspond to the
independent evaluator's stack-size failure. -/
theorem ExcessPushed.agrees
    (run : ExcessPushed p live response bias move sp low fs err data stop bytes
      array capacity items tokens s t)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    Script.eval flags .base checker 0 bytes [] = .error .stackSize ∧
      t.regs 0 = 0 ∧ Contents t.mem array items ∧
      (err ≠ 0 → DisjointRead (low + 16) 120 err 4 →
        (readLE t.mem err 4).truncate 32 = 7) :=
  run.2.2.refines seq size run.2.1 flags checker

/-- A responder supplies the interpreter's heap calls, the error
path's final reader delete, and the verifier's reached releases.
The checked code determines the stack contents and both results. -/
def ExcessRuntime (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (bias move sp low fs canary data stop : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) (program : List UInt8)
    (tokens : List Script.Token) : Prop :=
  let base := bias + coreAMD64VerifyScriptBase
  ∀ s, CheckedTrace p ⟨base, r, f, m, fs⟩ s → EvalCall base sp fs r 523 (r 6) 2304 s →
    Sequence.Runtime p live response bias move sp low fs (r 9) canary (base + 523)
      data stop s.regs s.flags s.mem program tokens ∧
    Excess.Cleanup p live response bias move sp low fs data stop program s ∧
    ∀ array capacity items t start,
      ExcessPushed p live response bias move sp low fs (r 9) data stop program
        array capacity items tokens s t →
      CheckedTrace p t start → start.pc = base + 750 →
      StackReleases p remaining response base sp array capacity items start

/-- The linked interpreter consumes the last token, returns false
and retains all caller-owned storage for the verifier's destructor. -/
theorem ExcessRuntime.returned
    (runtime : ExcessRuntime p live remaining response bias move sp low fs canary data stop
      r f m (op :: tail) tokens)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s)
    (prog : Eval.Program p s.mem (bias + coreAMD64EvalScriptBase) sp fs (r 9) canary
      (bias + coreAMD64VerifyScriptBase + 523) s.regs data stop (op :: tail))
    (env : Eval.Payload.Inputs p live s.mem s.regs (bias + coreAMD64EvalScriptBase) sp low fs (r 9)
      canary data (op :: tail).length)
    (empty : Output.Header s.mem (s.regs 7) 0 0 0)
    (apart : Eval.Outside (r 9) (s.regs 9) (s.regs 7) 24)
    (object : Eval.Numeric.Outside live low (s.regs 7) (s.regs 6) 32)
    (small : (op :: tail).length ≤ 10000) (policy : (s.regs 2).truncate 32 &&& 64 = 0)
    (seq : Spend.PushSequence (op :: tail) tokens) (depth : tokens.length = 1001)
    (entry : (⟨bias + coreAMD64EvalScriptBase, s.regs, s.flags, s.mem, fs⟩ : State) = s) :
    ∃ t array capacity items,
      ExcessPushed p live response bias move sp low fs (r 9) data stop (op :: tail)
        array capacity items tokens s t ∧
      ∀ k, CheckedTrace p t k → k.pc = bias + coreAMD64VerifyScriptBase + 750 →
        StackReleases p remaining response (bias + coreAMD64VerifyScriptBase)
          sp array capacity items k := by
  obtain ⟨calls, cleanup, releases⟩ := runtime s path start.1
  obtain ⟨array, count, items, back, history, order, last, t, trace, retOp, step, done⟩ :=
    Eval.Payload.returns_sequenceOverLimit prog env empty apart object small policy seq depth
      calls (by rw [entry]; exact cleanup)
  rw [entry] at history
  have made : ExcessPushed p live response bias move sp low fs (r 9) data stop (op :: tail)
      array count items tokens s t :=
    ⟨⟨back, last, history, trace, retOp, step⟩, order, done⟩
  exact ⟨t, array, count, items, made, fun k => releases _ _ _ _ k made⟩

end BtcLean.Impl.ISA.X86.Verify
