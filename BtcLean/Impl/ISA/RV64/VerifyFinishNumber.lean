import BtcLean.Impl.ISA.RV64.VerifyPlain
import BtcLean.Impl.ISA.RV64.VerifyNumericEmpty
import BtcLean.Impl.ISA.RV64.VerifyLegacy

/-!
  # The checked RV64 return for an inherited number

  An empty locking script performs no heap operations. The verifier
  must release the allocations made in scriptSig and preserve the
  remaining live reads all the way to the caller.

  Checked claims:
  * The destructor contract applies only to the addresses returned
    by the two actual allocation requests.
  * A numeric input and empty output reach the caller with a true
    result, optional status zero and all protected reads restored.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Success Both owned)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {s t : State}
  {bias sp low guard fn canary buf fresh : Word} {n : Nat}
  {live remaining : Word → Prop} {response : State → Option State}

/-- The runtime releases the two allocations made by the input script
at the destructor reached after the second pair of zero fills. -/
def ReleaseInput (p : Permissions) (live remaining : Word → Prop) (fn : Word)
    (response : State → Option State) (bias sp low : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ∀ s t u start buf fresh,
    Memset.Via p fn response [sp + 217, sp + 258]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s →
    Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t →
    Number.Allocation live p buf → StackMove.Allocation (owned live buf) p fresh →
    Memset.Via p fn response [sp + 345, sp + 386] t u →
    CheckedTrace p u start → start.pc = bias + coreRV64VerifyScriptBase + 380 →
    Releases p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 start

/-- The two releases and the final status write preserve all the
caller's protected reads after a successful stack test. -/
theorem throughPlain {base : Word}
    (keep : ∀ a k, Protected remaining sp low (r 15) a k →
      readLE s.mem a k = readLE m a k)
    (done : ThroughCleanup p remaining response base sp fresh buf 1 s (fun out =>
      ∃ heap, Routed sp (templateLow sp) s.mem heap ∧ Decided r remaining heap true out)) :
    ThroughCleanup p remaining response base sp fresh buf 1 s
      (Returned r remaining m sp low true 0) := by
  obtain ⟨start, mid, back, clean, dest, payload, free, before, out, tail, ret, step,
    heap, change, pc, restored, value, status, kept⟩ := done
  refine ⟨start, mid, back, clean, dest, payload, free, before, out, tail, ret, step,
    pc, restored, value, status, ?_⟩
  intro a k safe
  rw [kept.read safe.1, ← keep a k safe,
    ← change.2.2.1 _ _ safe.2.2.clear safe.2.2.templates]
  by_cases absent : r 15 = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (safe.2.2.2.2 absent).read_store]

/-- From the reached locking interpreter, an empty script preserves
the input number. With the two template rules and CLEANSTACK off,
the verifier returns true after freeing the same two allocations. -/
theorem finishNumericEmpty
    (pos : 0 < n) (bound : n ≤ 16)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (witness : r 13 &&& 2048 = 0) (clean : r 13 &&& 256 = 0)
    (empty : EmptyScript p m sp (r 15) (r 11))
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (h : Legacy p live remaining m bias sp low guard r)
    (call : EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 s)
    (bit : readLE s.mem (sp + 8) 8 = 0)
    (copy : EmptyCopy s.mem sp) (saved : Saved s.mem sp canary r)
    (byte : Number.Allocation live p buf)
    (item : StackMove.Allocation (owned live buf) p fresh)
    (header : Output.Header s.mem (sp + 56) fresh (fresh + 24) (fresh + 24))
    (holds : Output.Holds s.mem fresh buf (buf + 1) (Script.ScriptNum.encode n))
    (keep : ∀ a k, Protected live sp low (r 15) a k → readLE s.mem a k = readLE m a k)
    (runtime : ∀ start, CheckedTrace p s start →
      start.pc = bias + coreRV64VerifyScriptBase + 380 →
      Releases p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 start) :
    ∃ t, CheckedTrace p s t ∧
      ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 t
        (Returned r remaining m sp low true 0) := by
  have ctx := loaded.context frames
  obtain ⟨body, stub⟩ := h.prefix ctx num.number.write
  have current := ctx.protectedReads body stub h.slot keep
  have warm := h.environment num env keep
  have locking := empty.protectedSize (keep _ _ h.length)
  have outside {a : Word} {k : Nat} (alloc : Heap.Fresh live p.readable p.writable 0 0 a k) :
      Outside sp (r 15) a k :=
    ⟨(alloc.apart (h.frame.mono h.subset)).flip, (alloc.apart num.reserved.frame).flip,
      fun nz => (alloc.apart ((h.status nz).mono h.subset)).flip⟩
  have main := h.frame.mono h.subset
  have gap : Outside sp (r 15) fresh 24 :=
    ⟨positiveApart item main, positiveApart item num.reserved.frame,
      fun nz => positiveApart item ((h.status nz).mono h.subset)⟩
  obtain ⟨text, _, span, _⟩ := h.decision num loaded frames env stack link saved keep
  obtain ⟨t, path, choice, effect, flag, copy', saved', one⟩ :=
    numericAfterEmpty current warm call locking saved copy bit pos bound byte item
      (outside byte) gap header holds text (span.mono h.subset)
  have final := fun a k (ok : Protected live sp low (r 15) a k) =>
    (effect a k ok.2.2).trans (keep a k ok)
  obtain ⟨code, clear, _, cleanup⟩ := h.decision num loaded frames env stack link saved' final
  have slot := positiveSlot h.subset env h.status item
  have done := finishPlain code clear frames.2.1 witness flag clean choice cleanup
    env.value.2.2.clear env.value.2.2.templates one copy' gap.clear gap.templates slot
    (fun start trace => runtime start (path.trans trace))
  exact ⟨t, path, throughPlain (fun a k ok => final a k ⟨ok.1.mono h.subset, ok.2⟩) done⟩

end BtcLean.Impl.ISA.RV64.Verify
