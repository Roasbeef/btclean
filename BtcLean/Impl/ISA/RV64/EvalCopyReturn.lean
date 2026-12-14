import BtcLean.Impl.ISA.RV64.EvalCopyInsert

/-!
  # The linked RV64 interpreter return for OP_0

  An empty byte vector is still one element on the stack. The reader
  and copy helper share the 112-byte workspace below EvalScript. A
  single reached allocation supplies the element.

  Checked claims:
  * The interpreter checks the size and returns true with one empty item.
  * The caller recovers its saved registers and all disjoint live reads
    after the execution data and optional success writes.
  * The resulting stack agrees with the independent Script evaluator.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out : Memory}
  {r : Nat → Word} {base sp guard canary data stop fresh : Word}
  {t : State} {response : State → Option State}

/-- All live reads outside the two frames and caller stack header
observe exactly the specified execution data and status writes. -/
def Effects (live : Word → Prop) (r : Nat → Word) (sp : Word) (m out : Memory) : Prop :=
  ∀ a k, Span live a k → DisjointRead (sp + -112) 112 a k → DisjointRead sp 1744 a k →
    DisjointRead (r 10) 24 a k → readLE out a k = readLE (result r m) a k

/-- The external reads of a push and any suffix, away from the
optional status word, agree with the interpreter's data writes. -/
def OutsideReads (live : Word → Prop) (r : Nat → Word) (sp : Word) (m out : Memory) : Prop :=
  ∀ a k, Span live a k → DisjointRead (sp + -112) 112 a k → DisjointRead sp 1744 a k →
    DisjointRead (r 10) 24 a k → (r 16 ≠ 0 → DisjointRead (r 16) 4 a k) →
    readLE out a k = readLE (result r m) a k

/-- The success effects also hold with the status word excluded
from the preserved regions. -/
theorem Effects.outside (h : Effects live r sp m out) : OutsideReads live r sp m out :=
  fun a k span low high gap _ => h a k span low high gap

/-- The copy helper and the final status write preserve the external
effects of the reader on every live range outside both frames. -/
theorem effects (prefixRun : ∀ a n, Span live a n → DisjointRead (sp + -112) 112 a n →
      DisjointRead sp 1744 a n → readLE heap a n = readLE (pending r m) a n)
    (keep : Kept live sp (r 10) heap out) : Effects live r sp m (clearError (r 16) out) := by
  intro a k span child parent header
  apply Numeric.sameClear
  intro i hi
  have fits : i + 1 ≤ k := by omega
  have same := (keep _ _ (span.field i 1 fits) (child.field i 1 fits) (header.field i 1 fits)).trans
    (prefixRun _ _ (span.field i 1 fits) (child.field i 1 fits) (parent.field i 1 fits))
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- A finite successful interpreter return with an allocated stack
of size and capacity one whose only item is empty. -/
def Success (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (sp fresh : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ StackMove.Allocation live p fresh ∧
    Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds t.mem fresh 0 0 [] ∧ Effects live r sp m t.mem

/-- On a single OP_0 with minimal-push policy off and an unallocated
stack, EvalScript returns success and pushes one empty vector. The
only external request supplies 24 bytes for this element. -/
theorem returns_zero (prog : Program p m base sp guard canary r data stop [0])
    (env : Inputs p live m r base sp guard canary) (off : r 12 &&& 64 = 0)
    (runtime : StackCopy.Runtime p live response (base + -0x4b752) (sp + -112) ⟨base, r, m⟩) :
    ∃ before after fresh, ViaCopy p live response base sp fresh ⟨base, r, m⟩ before ∧
      (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before after ∧
      Success p live r m sp fresh after := by
  obtain ⟨s, prefixRun, state⟩ := ready prog env off
  obtain ⟨mid, fresh, via, alloc, item, header, keep, before, after, run, ret, step,
      pc, restored, ok, done⟩ := insert env prefixRun state runtime
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, frame, _⟩ := state
  have empty : Output.Holds mid.mem fresh 0 0 [] :=
    ⟨item, fun i hi => by simp at hi⟩
  have clear := Numeric.clearStack (err := r 16) header empty (by
    intro nz
    obtain ⟨span, gap⟩ := env.reserved.status nz
    exact ⟨gap, alloc.1.apart span, fun i hi => by simp at hi⟩)
  refine ⟨before, after, fresh, Numeric.ViaNew.append via run, ret, step,
    pc, restored, ok, alloc, ?_⟩
  rw [done]
  exact ⟨clear.1, clear.2, effects (fun a n _ => frame a n) keep⟩

/-- The new element and caller's stack header encode exactly the
successful base Script evaluation on the one-byte OP_0 program. -/
theorem Success.refines (ok : Success p live r m sp fresh t)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    Script.eval flags .base checker 0 [0] [] = .ok [[]] ∧
      Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh 0 0 [] := by
  obtain ⟨_, _, _, _, header, item, _⟩ := ok
  exact ⟨Script.Interpreter.eval_directPush (data := []) (by decide) (by decide), header, item⟩

end BtcLean.Impl.ISA.RV64.Eval.Copy
