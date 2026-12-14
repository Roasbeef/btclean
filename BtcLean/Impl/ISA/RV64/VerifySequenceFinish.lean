import BtcLean.Impl.ISA.RV64.VerifyStackReturn
import BtcLean.Impl.ISA.RV64.VerifySequenceSetup

/-!
  # Completing the RV64 verifier after a complete push sequence

  The interpreter returns its allocations, in chronological order,
  and a success bit. The verifier separately decides truth by
  scanning the last item and checking for unexpected witness data.

  Checked claims:
  * The checked interpreter result supplies the occupied array and
    all the bytes used by the last scan.
  * Both branches return to the original caller with the appropriate
    status and protected reads after all releases.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

variable {bias fn move data stop witness : Word} {op : UInt8} {tail : List UInt8}
  {enabled empty p2sh : Bool} {u : State} {tokens : List Script.Token}

/-- A successful interpreter call with a nonempty push sequence
provides the whole main stack at either return site. -/
theorem sequenceStackAt
    (seq : Spend.PushSequence (op :: tail) tokens)
    (order : items.map Prod.snd = tokens.map Script.Token.data)
    (dst : s.regs 10 = sp + 56)
    (post : Eval.Payload.Sequence.Success p live s.regs (child sp) array capacity items
      s.mem t) : MainStack p live t.mem sp array capacity items := by
  obtain ⟨_, _, _, fits, header, ⟨entries, owned, slots⟩, _⟩ := post
  rw [dst] at header
  refine ⟨?_, fits, header, slots, owned, entries⟩
  intro none
  rw [none, List.map_nil] at order
  exact List.cons_ne_nil _ _ (seq.nil_iff.mpr (List.map_eq_nil_iff.mp order.symm))

/-- A successful locking call makes the concrete occupied prefix
available to the verifier, with at least one item to inspect. -/
theorem sequenceStack
    (seq : Spend.PushSequence (op :: tail) tokens)
    (order : items.map Prod.snd = tokens.map Script.Token.data)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (post : Eval.Payload.Sequence.Success p live s.regs (child sp) array capacity items
      s.mem t) : MainStack p live t.mem sp array capacity items :=
  sequenceStackAt seq order call.2.2.1 post

/-- On the actual return from EvalScript, the linked verifier tests
the last item, applies the witness rule, releases the main stack and
returns the resulting register and status to the original caller. -/
theorem finishSequence {eval : Word}
    (seq : Spend.PushSequence (op :: tail) tokens)
    (order : items.map Prod.snd = tokens.map Script.Token.data)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144)
    (before : Preserved sp (r 15) m s.mem)
    (h : Continuation p live remaining base eval sp low (templateLow sp) guard canary witness r
      enabled empty p2sh s)
    (post : Eval.Payload.Sequence.Success p live s.regs (child sp) array capacity items
      s.mem t)
    (mapped : ∀ {a code}, Text.Mapped a code s.mem → TextAccess p a code.size →
      Span live a code.size → Text.Mapped a code t.mem)
    (runtime : ∀ start, CheckedTrace p t start → start.pc = base + 380 →
      StackReleases p remaining response base sp array capacity items start) :
    let value := Spend.pushTruth tokens
    let ok := value && !(enabled && !empty)
    ∃ u, CheckedTrace p t u ∧ ThroughStack p remaining response base sp array capacity items u
      (Returned r remaining m sp low ok (pushStatus value ok)) := by
  have view := sequenceStack seq order call post
  obtain ⟨ret, restored, ok, _, _, _, effects⟩ := post
  obtain ⟨image, ex, reserve⟩ := truthPrefix h.tests.code h.keep.verifier
  obtain ⟨u, scan, choice⟩ := view.choice seq order call ret restored ok h.tests.frame.1
    h.tests.align (mapped image ex reserve) ex
  refine ⟨u, scan, view.finish h call stack ?_ mapped before choice ?_⟩
  · intro a n span gap
    apply effects a n span
    rw [Eval.Numeric.readerBase stack]
    exact gap.storeField 32 112 (by decide)
  · exact fun start trace pc => runtime start (scan.trans trace) pc

end BtcLean.Impl.ISA.RV64.Verify
