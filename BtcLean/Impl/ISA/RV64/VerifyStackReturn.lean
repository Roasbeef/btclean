import BtcLean.Impl.ISA.RV64.VerifyStackChoice

/-!
  # Returning from the RV64 verifier with a sequence of pushes

  The top item determines the branch. In either case the
  verifier releases each occupied slot and the whole allocation
  before returning to its caller.

  Checked claims:
  * The verifier returns the supplied top truth value subject to
  the unexpected witness rule.
  * The status write and destructor preserve protected caller data.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

variable {eval witness : Word} {enabled empty p2sh value : Bool} {u : State}

/-- The branch reached by scanning the last payload determines
the verdict and the optional error. All occupied items are released
before returning, even when the top item is false. -/
theorem MainStack.finish (view : MainStack p live t.mem sp array capacity items)
    (h : Continuation p live remaining base eval sp low (templateLow sp) guard canary witness r
      enabled empty p2sh s)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144)
    (effects : Eval.Numeric.Effects live s.regs low (child sp) s.mem t.mem)
    (mapped : ∀ {a code}, Text.Mapped a code s.mem → TextAccess p a code.size →
      Span live a code.size → Text.Mapped a code t.mem)
    (before : Preserved sp (r 15) m s.mem)
    (truth : TopChoice base sp guard r s.regs t.mem value u)
    (runtime : ∀ start, CheckedTrace p u start → start.pc = base + 380 →
      StackReleases p remaining response base sp array capacity items start) :
    let ok := value && !(enabled && !empty)
    ThroughStack p remaining response base sp array capacity items u
      (Returned r remaining m sp low ok (pushStatus value ok)) := by
  have read : ∀ {a n}, Protected live sp low (r 15) a n →
      readLE t.mem a n = readLE s.mem a n := by
    intro a n safe
    obtain ⟨_, _, dst, _, _, _, _, record, status, _⟩ := call
    have fields : Fields sp (r 15) s.regs := ⟨.inr record, status⟩
    apply Eq.trans _ (Eval.result_read _ (fields.outside safe.2.2))
    apply effects _ _ safe.1 safe.2.1 safe.2.2.2.1
    rw [dst]
    exact safe.2.2.1.storeField 56 24 (by decide)
  have frame := h.cleanup.frame.2.mono h.subset
  obtain ⟨flag, copy, cleanup⟩ := h.afterPush (t := t) call stack effects read mapped
  have slot : StatusSlot p remaining sp guard array (r 15) := fun nz =>
    ⟨(h.env.status nz).1, h.status nz, (h.env.status nz).2.1, h.env.value.2.2.2.2 nz, by
      have fit := view.fits
      have pos := List.length_pos_of_ne_nil view.nonempty
      simpa using (view.apart ((h.status nz).mono h.subset)).field 0 24 (by omega)⟩
  cases value with
  | false =>
    obtain ⟨start, back, path, site, release, last, out, tail, ret, step,
        pc, restored, result, status, kept⟩ :=
      returnFalseStack cleanup truth copy (view.restrict h.subset) slot runtime
    exact ⟨start, back, path, site, release, last, out, tail, ret, step,
      pc, restored, result, status, externalAfterPush (s := s) (t := t)
        read before h.subset (fun _ _ _ _ => rfl) kept⟩
  | true =>
    have tests := h.tests.afterEval (s := s) (t := t) mapped read h.keep
    have safe : DisjointRead sp 128 guard 8 := by
      simpa using h.env.value.2.2.1.storeField 0 128 (by decide)
    rw [← truth.2.1] at tests cleanup flag copy view
    obtain ⟨start, back, path, site, release, last, out, tail, ret, step,
        heap, routed, pc, restored, result, status, kept⟩ :=
      finishStackShort tests h.clear truth h.ptr h.flag flag h.flags h.off cleanup safe view copy
        (by simpa using frame.field 0 128 (by decide)) h.slots h.subset slot runtime
    simp only [Bool.true_and]
    exact ⟨start, back, path, site, release, last, out, tail, ret, step,
      pc, restored, result, status, externalAfterPush (s := s) (t := t)
        read before h.subset routed.2.2.1 kept⟩

end BtcLean.Impl.ISA.RV64.Verify
