import BtcLean.Impl.ISA.X86.VerifySequenceFinish
import BtcLean.Impl.ISA.X86.EvalPayloadSequencePath

/-!
  # The checked x86-64 locking return for a sequence

  The interpreter leaves an array with possibly unused capacity.
  Its occupied slots are in push order. Reading their payloads in
  reverse gives the independent evaluator's entire result stack.

  Checked claims:
  * The interpreter history and actual RET lead to the caller and the owned stack.
  * The represented stack agrees with every payload of the base evaluator.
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

/-- Starting at the locking call, the complete interpreter history
through the reader release and actual RET leaves the specified
allocated stack in push order. -/
def SequencePushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs err data stop : Word) (program : List UInt8)
    (array : Word) (capacity : Nat) (items : Items) (tokens : List Script.Token)
    (s t : State) : Prop :=
  (∃ back before, Sequence.Reached p live response bias move sp low fs data stop program
      s array capacity items back ∧
    CheckedTrace p back before ∧ firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    CheckedStep p before t) ∧
  items.map Prod.snd = tokens.map Script.Token.data ∧
  Sequence.Success p live s.regs sp low fs err (bias + coreAMD64VerifyScriptBase + 523)
    array capacity items s.mem t

/-- At the checked interpreter return the array represents exactly
the reversed payloads of the independent evaluator, including the
final payload that the verifier will test. -/
theorem SequencePushed.agrees
    (run : SequencePushed p live response bias move sp low fs (r 9) data stop (op :: tail)
      array capacity items tokens s t)
    (call : EvalCall (bias + coreAMD64VerifyScriptBase) sp fs r 523 (r 6) 2304 s)
    (seq : Spend.PushSequence (op :: tail) tokens) (size : (op :: tail).length ≤ 10000)
    (limit : tokens.length ≤ 1000) (flags : Script.Flags) (checker : Script.SignatureChecker) :
    MainStack p live t.mem sp array capacity items ∧
      Script.eval flags .base checker 0 (op :: tail) [] = .ok (items.map Prod.snd).reverse := by
  refine ⟨sequenceStack seq run.2.1 call run.2.2, ?_⟩
  rw [run.2.1]
  exact Spend.eval_pushSequence flags checker seq size limit

end BtcLean.Impl.ISA.X86.Verify
