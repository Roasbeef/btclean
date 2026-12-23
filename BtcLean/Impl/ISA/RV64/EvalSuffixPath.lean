import BtcLean.Impl.ISA.RV64.EvalPayloadSequence

/-!
  # Linked RV64 rejection with a populated stack

  Checked claims:
  * The successful iterations, checked final read and reader deletion
    preserve all live caller code.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence (Reached retainedCaller)
open StackItems (Items)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn sp array a : Word} {s t : State} {count : Nat} {items : Items}

/-- After publishing the last complete payload the interpreter
checks the failed read, reports the error and deletes its reader. -/
def Run (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (s : State) (array : Word) (count : Nat) (items : Items)
    (t : State) : Prop :=
  let base := bias + coreRV64EvalScriptBase
  ∃ buf cap last failed, Reached p live response base fn sp s items array count buf cap last ∧
    last.pc = base + 372 ∧ CheckedTrace p last failed ∧ failed.pc = base + 400 ∧
    failed.regs 10 = 0 ∧ readLE failed.mem (sp + 204) 4 = 0xff ∧
    ViaDelete p (Sequence.retained live sp items array count) response base sp buf cap failed t

/-- The original caller code survives all calls and releases. -/
theorem Run.mapped {code : Array (BitVec 8)}
    (path : Run p live response bias fn sp s array count items t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) (low : DisjointRead (sp + -112) 112 a code.size) :
    Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, _, start, _, read, _, _, _, _, request, _, resume⟩ := path
  have after := read.mapped (start.mapped image ex span) ex.2
  exact resume.2.2.mapped (retainedCaller _ _ _ span low) (request.1.mapped after ex.2)

/-- A failed read returns zero with optional status 15 and
preserves the array and all published payloads for cleanup. -/
def Failed (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (sp array : Word) (count : Nat) (items : Items) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧
    (r 16 ≠ 0 → (readLE t.mem (r 16) 4).truncate 32 = 15) ∧ items.length ≤ count ∧
    Output.Header t.mem (r 10) array (array + word (24 * items.length))
      (array + word (24 * count)) ∧
    Appended p live t.mem array count items ∧ Eval.Copy.OutsideReads live r sp m t.mem

end BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix
