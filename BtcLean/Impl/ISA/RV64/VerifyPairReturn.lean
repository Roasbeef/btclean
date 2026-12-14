import BtcLean.Impl.ISA.RV64.VerifyPairStart
import BtcLean.Impl.ISA.RV64.VerifyPairOutcome
import BtcLean.Impl.ISA.RV64.VerifyPushReturn

/-!
  # RV64 VerifyScript after the second nonempty push

  Both branches use the checked three-call destructor. Only a true
  top item proceeds through the template and witness checks.

  Checked claims:
  * A false second payload returns false with status two.
  * A true second payload passes unless a witness is unexpected.
  * The specified status and protected caller reads survive cleanup.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary verdict buf cap fresh link ptr size array addr last limit : Word}
  {live keep : Word → Prop} {response : State → Option State} {s t u v : State}
  {n k : Nat}

variable {eval fn dest witness low : Word} {remaining : Word → Prop}
  {bytes payload : List UInt8} {enabled empty p2sh : Bool}

/-- After two nonempty pushes the verifier branches on the complete
truth scan, checks for an unexpected witness only on the true branch,
and releases both payloads and their array before returning. -/
theorem PairPushed.finish
    (run : PairPushed p live response eval fn sp ptr dest array addr bytes payload s t)
    (h : Continuation p live remaining base eval sp low (templateLow sp) guard canary witness r
      enabled empty p2sh s)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144) (write : Span p.writable (child sp + -112) 112)
    (before : Preserved sp (r 15) m s.mem)
    (truth : TopChoice base sp guard r s.regs t.mem (Script.castToBool payload) u)
    (runtime : ∀ start, CheckedTrace p u start → start.pc = base + 380 →
      PairReleases p remaining response base sp array ptr addr bytes.length payload.length start) :
    let ok := Script.castToBool payload && !(enabled && !empty)
    ThroughPair p remaining response base sp array ptr addr bytes.length payload.length u
      (Returned r remaining m sp low ok (pushStatus (Script.castToBool payload) ok)) := by
  have frame := h.cleanup.frame.2.mono h.subset
  obtain ⟨flag, copy, cleanup⟩ :=
    h.afterPush (t := t) call stack (run.effects stack) (fun safe => run.read call stack safe)
      (fun image ex span => run.mapped write image ex span)
  obtain ⟨first, slots, second⟩ := run.allocations
  have alloc := freshPrior slots (live := live) (fun _ hx => .inl hx)
  obtain ⟨header, one, two⟩ := run.items call truth
  have item : TwoItems p remaining u.mem sp array ptr addr bytes.length payload.length :=
    ⟨header, one.1, two.1, freshPrior first h.subset,
      freshPrior slots (fun _ hx => hx.imp_left (h.subset _)),
      freshPrior second (fun _ hx => hx.imp_left (fun hz => hz.imp_left (h.subset _)))⟩
  have slot : StatusSlot p remaining sp guard array (r 15) := fun nz =>
    ⟨(h.env.status nz).1, h.status nz, (h.env.status nz).2.1, h.env.value.2.2.2.2 nz, by
      simpa using (alloc.1.apart ((h.status nz).mono h.subset)).field 0 24 (by decide)⟩
  cases value : Script.castToBool payload with
  | false =>
    rw [truth.2.1] at item
    rw [value] at truth
    obtain ⟨start, back, path, site, release, last, out, tail, ret, step,
        pc, restored, result, status, kept⟩ := returnFalsePair cleanup truth copy item slot runtime
    exact ⟨start, back, path, site, release, last, out, tail, ret, step,
      pc, restored, result, status, externalAfterPush (s := s) (t := t)
        (fun safe => run.read call stack safe) before h.subset
        (fun _ _ _ _ => rfl) kept⟩
  | true =>
    rw [value] at truth
    have tests := h.tests.afterEval (s := s) (t := t) (fun image ex span =>
      run.mapped write image ex span) (fun safe => run.read call stack safe) h.keep
    have gap : DisjointRead sp 128 array 48 := by
      simpa using (alloc.1.apart frame).storeField 0 128 (by decide)
    have safe : DisjointRead sp 128 guard 8 := by
      simpa using h.env.value.2.2.1.storeField 0 128 (by decide)
    rw [← truth.2.1] at tests cleanup flag copy
    obtain ⟨start, back, path, site, release, last, out, tail, ret, step,
        heap, routed, pc, restored, result, status, kept⟩ :=
      finishPairShort tests h.clear truth h.ptr h.flag flag h.flags h.off cleanup safe item copy
        gap (alloc.1.apart h.slots) slot runtime
    simp only [Bool.true_and]
    exact ⟨start, back, path, site, release, last, out, tail, ret, step,
      pc, restored, result, status, externalAfterPush (s := s) (t := t)
        (fun safe => run.read call stack safe) before h.subset routed.2.2.1 kept⟩

end BtcLean.Impl.ISA.RV64.Verify
