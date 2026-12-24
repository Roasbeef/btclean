import BtcLean.Impl.ISA.RV64.EvalCopyBegin
import BtcLean.Impl.ISA.RV64.EvalCopyLoop

/-!
  # RV64 EvalScript on OP_0 followed by up to 201 NOPs

  A leading OP_0 creates a single empty vector. The NOP suffix
  needs no additional allocation and never changes that item.

  Checked claims:
  * The linked interpreter succeeds with the original link and saved
    registers and a one-element stack.
  * The only external call supplies 24 bytes. Every live read outside
    the two frames and stack header agrees with the execution-data and
    success-status writes.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload (CopiedReads)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out saved : Memory}
  {r : Nat → Word} {base sp guard canary data stop fresh : Word}
  {s t : State} {response : State → Option State} {n : Nat}

/-- Before reporting status the loop preserves the main header,
its single empty item and every protected external read. -/
theorem Suffix.preserved (extra : Suffix p live m r base sp data n)
    (env : Inputs p live m r base sp guard canary)
    (alloc : StackMove.Allocation live p fresh)
    (item : Output.Header heap fresh 0 0 0)
    (header : Output.Header heap (r 10) fresh (fresh + 24) (fresh + 24))
    (prior : CopiedReads live r sp m heap) (frame : AfterRead r heap out sp) :
    Output.Header out (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds out fresh 0 0 [] ∧ CopiedReads live r sp m out := by
  have start := extra.restart env prior
  have kept (a : Word) (k : Nat) (low : DisjointRead (sp + -112) 112 a k)
      (high : DisjointRead sp 1744 a k) : readLE out a k = readLE heap a k :=
    (frame a k low high).trans (start a k low high).symm
  have same {a b c d : Word} (h : Output.Header heap a b c d)
      (low : DisjointRead (sp + -112) 112 a 24) (high : DisjointRead sp 1744 a 24) :
      Output.Header out a b c d :=
    h.after fun i hi => kept _ _ (low.field i 8 hi) (high.field i 8 hi)
  have stack := same header env.copy.stackVec.2.2.2.2 env.reserved.away.flip
  have empty : Output.Holds out fresh 0 0 [] :=
    ⟨same item (alloc.1.apart env.copy.frame) (alloc.1.apart env.reserved.frame),
      fun i hi => by simp at hi⟩
  exact ⟨stack, empty, fun a k span low high gap =>
    (kept a k low high).trans (prior a k span low high gap)⟩

/-- The NOP loop keeps both stack headers and preserves the original
execution-data effects on the live bytes outside those headers and
the two private frames. -/
theorem Suffix.result (extra : Suffix p live m r base sp data n)
    (env : Inputs p live m r base sp guard canary)
    (alloc : StackMove.Allocation live p fresh)
    (item : Output.Header heap fresh 0 0 0)
    (header : Output.Header heap (r 10) fresh (fresh + 24) (fresh + 24))
    (prior : CopiedReads live r sp m heap) (finish : Unchanged r heap sp t) :
    Success p live r m sp fresh t := by
  obtain ⟨pc, restored, ok, out, frame, done⟩ := finish
  obtain ⟨stack, empty, same⟩ := extra.preserved env alloc item header prior frame
  have clear := Numeric.clearStack (err := r 16) stack empty (by
    intro nz
    obtain ⟨span, gap⟩ := env.reserved.status nz
    exact ⟨gap, alloc.1.apart span, fun i hi => by simp at hi⟩)
  refine ⟨pc, restored, ok, alloc, ?_⟩
  rw [done]
  refine ⟨clear.1, clear.2, ?_⟩
  intro a k span low high gap
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ k := by omega
  have val := same _ _ (span.field i 1 fits) (low.field i 1 fits) (high.field i 1 fits)
    (gap.field i 1 fits)
  rw [readByte, readByte] at val
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) val

/-- The linked interpreter executes OP_0 and one through 201 following
NOPs, returning true with exactly one empty item. Only the copy helper
requests an allocation. -/
theorem returns_zeroNops (positive : 0 < n) (bound : n ≤ 201)
    (prog : Program p m base sp guard canary r data stop (0 :: List.replicate n 97))
    (env : Inputs p live m r base sp guard canary)
    (extra : Suffix p live m r base sp data ((0 : UInt8) :: List.replicate n 97).length)
    (off : r 12 &&& 64 = 0)
    (runtime : StackCopy.Runtime p live response (base + -0x4b752) (sp + -112) ⟨base, r, m⟩) :
    ∃ before after fresh, ViaCopy p live response base sp fresh ⟨base, r, m⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      Success p live r m sp fresh after := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  have first := prog
  rw [List.replicate_succ] at first
  obtain ⟨s, fresh, via, alloc, item, header, prior, waiting, _, _, exit⟩ :=
    beginSuffix first env off (by simp; omega) runtime
  obtain ⟨before, after, run, ret, step, finish⟩ :=
    extra.loop prog env prior via header waiting exit (by omega)
  exact ⟨before, after, fresh, Numeric.ViaNew.append via run, ret, step,
    extra.result env alloc item header prior finish⟩

end BtcLean.Impl.ISA.RV64.Eval.Copy
