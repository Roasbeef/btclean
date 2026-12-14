import BtcLean.Impl.ISA.X86.VerifySequencePushed
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceRuntime

/-!
  # The x86-64 verifier's push-sequence runtime calls

  The same external service answers both the interpreter and
  the final destructor. The verifier supplies the checked locking
  call as the starting point for all these obligations.

  Checked claims:
  * An exhausted interpreter history and checked RET require only the releases
    reached by the verifier on that return.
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

/-- The runtime covers the second interpreter call and the stack
deletes reached after its actual checked return. It supplies neither
the interpreter's output stack nor the verifier's result. -/
def SequenceRuntime (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (bias move sp low fs canary data stop : Word)
    (r : Nat → Word) (f : Flags) (m : Memory) (program : List UInt8)
    (tokens : List Script.Token) : Prop :=
  let base := bias + coreAMD64VerifyScriptBase
  ∀ s, CheckedTrace p ⟨base, r, f, m, fs⟩ s → EvalCall base sp fs r 523 (r 6) 2304 s →
    Sequence.Runtime p live response bias move sp low fs (r 9) canary (base + 523)
      data stop s.regs s.flags s.mem program tokens ∧
    ∀ array capacity items t start,
      SequencePushed p live response bias move sp low fs (r 9) data stop program
        array capacity items tokens s t →
      CheckedTrace p t start → start.pc = base + 750 →
      StackReleases p remaining response base sp array capacity items start

/-- An exhausted history followed by the interpreter's RET exposes
both the represented result and the release contract at each checked
arrival at the verifier's destructor. -/
theorem SequenceRuntime.returned
    (runtime : SequenceRuntime p live remaining response bias move sp low fs canary data stop
      r f m bytes tokens)
    (path : CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r m s)
    (run : ∃ array count items back,
      Sequence.Reached p live response bias move sp low fs data stop bytes s
        array count items back ∧
      items.map Prod.snd = tokens.map Script.Token.data ∧
      Returns p back (Sequence.Success p live s.regs sp low fs (r 9)
        (bias + coreAMD64VerifyScriptBase + 523) array count items s.mem)) :
    ∃ t array capacity items,
      SequencePushed p live response bias move sp low fs (r 9) data stop bytes
        array capacity items tokens s t ∧
      ∀ k, CheckedTrace p t k → k.pc = bias + coreAMD64VerifyScriptBase + 750 →
        StackReleases p remaining response (bias + coreAMD64VerifyScriptBase)
          sp array capacity items k := by
  obtain ⟨array, count, items, back, history, values, last, t, trace, retOp, step, done⟩ := run
  have made : SequencePushed p live response bias move sp low fs (r 9) data stop bytes
      array count items tokens s t :=
    ⟨⟨back, last, history, trace, retOp, step⟩, values, done⟩
  exact ⟨t, array, count, items, made, fun k => (runtime s path start.1).2 _ _ _ _ k made⟩

end BtcLean.Impl.ISA.X86.Verify
