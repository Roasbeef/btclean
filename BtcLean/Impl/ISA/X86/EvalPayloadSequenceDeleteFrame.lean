import BtcLean.Impl.ISA.X86.EvalPayloadSequenceDelete

/-!
  # The x86-64 interpreter frame after reader release

  The outer stack header is a caller object separate from the
  payload allocations. Other caller reads can observe only the
  specified execution-data stores and status report.

  Checked claims:
  * The original stack object still names the occupied prefix and full array.
  * All caller reads outside the scratch frames and stack object
    match the interpreter effect contract.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory}
  {base sp low fs err canary ret data stop array buf last a : Word} {items : Items}
  {k n cap count : Nat} {response : State → Option State} {s t : State}

/-- The final interpreter writes and the reader release preserve
the outer stack header and all caller reads outside the specified
outputs, helper space and interpreter frame. -/
theorem Frame.returned (frame : Frame p live r m low sp fs err ret stop heap)
    (env : Inputs p live m r base sp low fs err canary data k)
    (head : Output.Header heap (r 7) array (array + word (24 * items.length))
      (array + word (24 * count)))
    (stable : Heap.Preserved (protect live low array count items)
      (sp - 8) 8 (reportSuccess (increment heap sp) err) out) :
    Output.Header out (r 7) array (array + word (24 * items.length))
      (array + word (24 * count)) ∧ Numeric.Effects live r low sp err m out := by
  have same {a : Word} {j : Nat} (span : Span live a j) (gap : DisjointRead low 136 a j) :
      readLE out a j = readLE (reportSuccess (increment heap sp) err) a j :=
    stable _ _ (callerSpan _ _ _ span (gap.storeField 16 112 (by decide)))
      (linkAway env.copy.depth gap)
  refine ⟨head.after ?_, ?_⟩
  · intro i hi
    exact (same (env.copy.output.1.field i 8 hi) (env.copy.output.2.2.2.field i 8 hi)).trans
      (final_read ((env.reserved.away.flip.storeField 108 4 (by decide)).field i 8 hi)
        fun nz => (env.reserved.status nz).2.field i 8 hi)
  intro a j span gap parent away
  rw [same span gap]
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ j := hi
  have above := parent.field i 1 fits
  have eq : readLE (increment heap sp) (a + word i) 1 =
      readLE (pending err (r 9) m) (a + word i) 1 := by
    rw [increment, (above.storeField 108 4 (by decide)).read_store]
    exact frame.prior _ _ ⟨span.field i 1 fits, gap.field i 1 fits, away.field i 1 fits⟩ above
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
