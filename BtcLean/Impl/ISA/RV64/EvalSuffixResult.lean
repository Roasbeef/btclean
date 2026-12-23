import BtcLean.Impl.ISA.RV64.EvalSuffixPath

/-!
  # Returning the RV64 interpreter stack after a failed read

  Checked claims:
  * Reporting an invalid opcode and releasing the reader preserve
    all occupied slots and every payload.
  * External reads outside the status and private frames are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence
open StackItems (Items)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop}
  {base sp guard canary stop cursor buf array a : Word} {r : Nat → Word}
  {m heap : Memory} {s t : State} {cap count k : Nat} {items : Items}

/-- Reporting a bad opcode preserves reads outside the optional status. -/
theorem reportRead {err : Word} (away : err ≠ 0 → DisjointRead err 4 a k) :
    readLE (report heap err 15) a k = readLE heap a k := by
  by_cases absent : err = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (away absent).read_store]

/-- The status and stack remain visible after the return, while all
other caller reads outside the temporary frames are unchanged. -/
theorem returned
    (state : Current p live base sp guard canary stop r m items array count buf cap cursor s)
    (copy : Eval.Copy.Inputs p live m r base sp guard canary)
    (status : r 16 ≠ 0 → DisjointRead (sp + -112) 112 (r 16) 4)
    (pc : t.pc = r 1) (abi : GetOp.Restored r t.regs) (no : t.regs 10 = 0)
    (keep : Tokenizer.Keeps (Sequence.retained live sp items array count)
      (report s.mem (r 16) 15) t.mem) :
    Failed p live r sp array count items m t := by
  have stack := retainedCaller items array count copy.copy.stackVec.1 copy.copy.stackVec.2.2.2.2
  refine ⟨pc, abi, no, ?_, state.stack.fits,
    state.stack.header.after (fun i hi => (keep.read (stack.field i 8 hi)).trans
      (reportRead (fun nz => (copy.reserved.status nz).2.field i 8 hi))),
    ?_, ?_⟩
  · intro nz
    rw [keep.read (retainedCaller _ _ _ (copy.reserved.status nz).1 (status nz)), report,
      ite_eq_right nz, readLE_store32]
    rfl
  · apply state.stack.afterReads
    intro a k span gap
    have low := gap _ _ copy.copy.frame
    have active : Span (Sequence.retained live sp items array count) a k :=
      ⟨span.1, fun i hi => ⟨span.2 i hi, low i hi⟩⟩
    exact (keep.read active).trans (reportRead fun nz => gap _ _ (copy.reserved.status nz).1)
  intro a k span low high obj gap
  rw [keep.read (retainedCaller _ _ _ span low), reportRead gap,
    state.frame.prior _ _ span low high obj]
  exact (clearError_read (m := pending r m) gap).symm

end BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix
