import BtcLean.Impl.ISA.RV64.EvalPayloadSequence
import BtcLean.Impl.ISA.Spend.PushSequenceOverLimit

/-!
  # The first excess push on RV64

  The append happens before the depth check. The 1001 slots remain
  live when the interpreter releases its reader and reports failure.
  The caller can inspect and destroy the array without relying on
  any of the retired reader storage.

  Checked claims:
  * The checked loop and reader deletion preserve live caller code.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Excess

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence (Current Reached Store Stable Registers retainedCaller)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- The existing sequence runtime handles the reader, insertion and
copy requests. On the excess branch the reader is released from the
depth error site, with the actual new stack still protected. -/
structure Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (s : State) (tokens : List Script.Token) : Prop where
  /-- The same responder handles all requests leading up to the error. -/
  sequence : Sequence.Runtime p live response bias fn sp s tokens
  /-- The last delete is conditional on the reached failure branch and
  the exact reader allocation. Its storage and helper spills may change. -/
  release : ∀ items array buf cap t,
    Reached p live response (bias + coreRV64EvalScriptBase) fn sp s items array 1024 buf cap t →
    t.pc = bias + coreRV64EvalScriptBase + 5608 →
    items.length = 1001 → Store p live t.mem (s.regs 10) items array 1024 buf cap →
    Span (fun x => ¬Sequence.retained live sp items array 1024 x) buf cap →
    Span (fun x => ¬Sequence.retained live sp items array 1024 x) (sp + -112) 112 →
    Releases p (Sequence.retained live sp items array 1024) response
      (bias + coreRV64EvalScriptBase) sp buf cap t

/-- The first excess item has been published and the checked depth
branch has selected the error before the final reader delete. -/
def Run (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (s : State) (array : Word) (items : Items) (t : State) : Prop :=
  let base := bias + coreRV64EvalScriptBase
  ∃ buf cap last, Reached p live response base fn sp s items array 1024 buf cap last ∧
    last.pc = base + 5608 ∧
    ViaDelete p (Sequence.retained live sp items array 1024) response base sp buf cap last t

/-- The original caller code survives all calls and releases. -/
theorem Run.mapped {code : Array (BitVec 8)}
    (path : Run p live response bias fn sp s array items t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) (low : DisjointRead (sp + -112) 112 a code.size) :
    Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, prefixRun, _, _, request, _, resume⟩ := path
  have before := request.1.mapped (prefixRun.mapped image ex span) ex.2
  exact resume.2.2.mapped (retainedCaller _ _ _ span low) before

/-- A depth failure returns zero and optional status seven. All
1001 occupied slots and their payloads remain available for cleanup. -/
def Failed (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (sp array : Word) (items : Items) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧
    (r 16 ≠ 0 → (readLE t.mem (r 16) 4).truncate 32 = 7) ∧ items.length = 1001 ∧
    Output.Header t.mem (r 10) array (array + word (24 * items.length))
      (array + word (24 * 1024)) ∧
    Appended p live t.mem array 1024 items ∧ Eval.Copy.OutsideReads live r sp m t.mem

end BtcLean.Impl.ISA.RV64.Eval.Payload.Excess
