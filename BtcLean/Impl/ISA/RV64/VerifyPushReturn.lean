import BtcLean.Impl.ISA.RV64.VerifyPushTest

/-!
  # Returning the RV64 verifier verdict for one data push

  A false item goes directly to error two. A true item reaches the
  two optional template predicates and the unexpected witness rule.
  The interpreter owns neither stack allocation after returning.

  Checked claims:
  * The caller's flag, saved registers, guard and the template inputs
    all survive the interpreter call.
  * Both decisions release the backing buffer with its actual capacity
    and then the single vector element.
  * The verifier returns the computed verdict with the corresponding
    optional status and preserves the caller's protected data.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live remaining : Word → Prop}
  {response : State → Option State} {s t u : State} {m : Memory}
  {base eval fn sp guard canary witness low fresh ptr buf : Word}
  {enabled empty p2sh : Bool} {bytes : List UInt8}

/-- A false stack top takes priority over unexpected witness data. -/
def pushStatus (truth ok : Bool) : Word := if truth then finalCode ok else 2

/-- The interpreter's protected reads, mapped images and frame
effects preserve the caller's saved P2SH bit, empty copy and cleanup
state independently of how many stack entries it produced. -/
theorem Continuation.afterPush
    (h : Continuation p live remaining base eval sp low (templateLow sp) guard canary witness r
      enabled empty p2sh s)
    (call : EvalCall base sp guard r 328 (r 11) 344 s) (stack : child sp = low + 144)
    (effects : Eval.Numeric.Effects live s.regs low (child sp) s.mem t.mem)
    (read : ∀ {a n}, Protected live sp low (r 15) a n → readLE t.mem a n = readLE s.mem a n)
    (mapped : ∀ {a code}, Text.Mapped a code s.mem → TextAccess p a code.size →
      Span live a code.size → Text.Mapped a code t.mem) :
    readLE t.mem (sp + 8) 8 = (if p2sh then 1 else 0) ∧ EmptyCopy t.mem sp ∧
      Cleanup p remaining base sp guard canary r t.mem := by
  obtain ⟨bit, copy, saved⟩ := frameAfterEval h.env call stack (h.cleanup.frame.2.mono h.subset)
    effects h.copy h.cleanup.saved
  have env := h.cleanup
  have key := read (a := guard) (n := 8) ⟨env.key.2.1.mono h.subset, h.key, h.env.value.2.2⟩
  exact ⟨bit.trans h.bit, copy,
    ⟨mapped env.code.1 env.code.2.1 (env.code.2.2.mono h.subset), env.code.2⟩,
    ⟨mapped env.release.1 env.release.2.1 (env.release.2.2.mono h.subset), env.release.2⟩,
    env.frame, env.aligned, env.caller, saved, env.key.1, env.key.2.1, key.trans env.key.2.2⟩

/-- The final report changes no protected bytes outside the optional
status field and the verifier's working storage. -/
theorem externalAfterPush {heap out : Memory} {code : Word}
    (read : ∀ {a n}, Protected live sp low (r 15) a n → readLE t.mem a n = readLE s.mem a n)
    (before : Preserved sp (r 15) m s.mem) (subset : ∀ x, remaining x → live x)
    (same : ∀ a n, DisjointRead sp 128 a n → DisjointRead (templateLow sp) 120 a n →
      readLE heap a n = readLE t.mem a n)
    (keep : Tokenizer.Keeps remaining (report heap (r 15) code) out) :
    ∀ a n, Protected remaining sp low (r 15) a n → readLE out a n = readLE m a n := by
  intro a n safe
  have prior := read (a := a) (n := n) ⟨safe.1.mono subset, safe.2⟩
  rw [keep.read safe.1, ← before _ _ safe.2.2, ← prior,
    ← same _ _ safe.2.2.clear safe.2.2.templates]
  by_cases absent : r 15 = 0
  · rw [report, ite_eq_left absent]
  rw [report, ite_eq_right absent, (safe.2.2.2.2 absent).read_store]

/-- After one nonempty push the verifier branches on the complete
truth scan, checks for an unexpected witness only on the true branch,
and releases both owned allocations before returning. -/
theorem Pushed.finish
    (run : Pushed p live response eval fn sp buf fresh ptr bytes s t)
    (h : Continuation p live remaining base eval sp low (templateLow sp) guard canary witness r
      enabled empty p2sh s)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144) (write : Span p.writable (child sp + -112) 112)
    (before : Preserved sp (r 15) m s.mem)
    (truth : TopChoice base sp guard r s.regs t.mem (Script.castToBool bytes) u)
    (runtime : ∀ start, CheckedTrace p u start → start.pc = base + 380 →
      Releases p remaining response base sp fresh ptr (word bytes.length) start) :
    let ok := Script.castToBool bytes && !(enabled && !empty)
    ThroughCleanup p remaining response base sp fresh ptr (word bytes.length) u
      (Returned r remaining m sp low ok (pushStatus (Script.castToBool bytes) ok)) := by
  have frame := h.cleanup.frame.2.mono h.subset
  obtain ⟨flag, copy, cleanup⟩ :=
    h.afterPush (t := t) call stack (run.effects stack) (fun safe => run.read call stack safe)
      (fun image ex span => run.mapped write image ex span)
  have item := run.item call
  have alloc := run.2.1
  have slot : StatusSlot p remaining sp guard fresh (r 15) := fun nz =>
    ⟨(h.env.status nz).1, h.status nz, (h.env.status nz).2.1, h.env.value.2.2.2.2 nz,
      alloc.1.apart ((h.status nz).mono h.subset)⟩
  cases value : Script.castToBool bytes with
  | false =>
    rw [value] at truth
    obtain ⟨start, mid, back, path, dest, drop, release, last, out, tail, ret, step,
        pc, restored, result, status, kept⟩ := returnFalseItem cleanup truth copy item slot runtime
    exact ⟨start, mid, back, path, dest, drop, release, last, out, tail, ret, step,
      pc, restored, result, status, externalAfterPush (s := s) (t := t)
        (fun safe => run.read call stack safe) before h.subset
        (fun _ _ _ _ => rfl) kept⟩
  | true =>
    rw [value] at truth
    have tests := h.tests.afterEval (s := s) (t := t) (fun image ex span =>
      run.mapped write image ex span) (fun safe => run.read call stack safe) h.keep
    have gap : DisjointRead sp 128 fresh 24 := by
      simpa using (alloc.1.apart frame).storeField 0 128 (by decide)
    have safe : DisjointRead sp 128 guard 8 := by
      simpa using h.env.value.2.2.1.storeField 0 128 (by decide)
    rw [← truth.2.1] at tests cleanup flag item copy
    obtain ⟨start, mid, back, path, dest, drop, release, last, out, tail, ret, step,
        heap, routed, pc, restored, result, status, kept⟩ :=
      finishShort tests h.clear truth h.ptr h.flag flag h.flags h.off cleanup safe item copy
        gap (alloc.1.apart h.slots) slot runtime
    simp only [Bool.true_and]
    exact ⟨start, mid, back, path, dest, drop, release, last, out, tail, ret, step,
      pc, restored, result, status, externalAfterPush (s := s) (t := t)
        (fun safe => run.read call stack safe) before h.subset routed.2.2.1 kept⟩

end BtcLean.Impl.ISA.RV64.Verify
