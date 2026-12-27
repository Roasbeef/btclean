import BtcLean.Impl.ISA.X86.FetchAllRun

/-!
  # The arguments of fetchPrevOuts in a later memory on x86-64

  The caller of NewEngine states its facts about the memory before the call.
  NewEngine calls fetchPrevOuts later. The inputs still have their values then.

  Checked claims:
  * The facts about a caller with these inputs hold for each later memory.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend

/-- The inputs of a frame may be compared with any memory in which they have the
same values. -/
theorem GoFrame.since {p : Permissions} {H : GoHeap} {a : StackArea} {g : Word} {I : Word → Prop}
    {start m heap : Memory} (f : GoFrame p H a g I m heap) (same : ∀ x, I x → m x = start x) :
    GoFrame p H a g I start heap :=
  { f with
    bound := by
      rw [← TxRead.Spans.keep same f.guard.2.2]
      exact f.bound
    mark := by
      rw [← TxRead.Spans.keep same f.guard.2.2]
      exact f.mark
    same := fun x mem => (f.same x mem).trans (same x mem) }

namespace X86

/-- The same for the entry of a function. -/
theorem GoEnter.since {p : Permissions} {H : GoHeap} {depth slots : Nat} {base : Word}
    {code : Array (BitVec 8)} {I : Word → Prop} {start m : Memory} {s : State}
    (h : GoEnter p H depth slots base code I m s) (same : ∀ x, I x → m x = start x) :
    GoEnter p H depth slots base code I start s := { h with frame := h.frame.since same }

namespace FetchAll

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start m : Memory}
  {depth e fee most : Nat} {tx itab obj method : Word} {answer : OutPoint → Option TxOut}
  {outs : List TxOut}

/-- The fetcher serves the same lookups later. -/
theorem Fetches.now (h : Fetches p lib H I start depth fee most method obj answer)
    (same : ∀ x, I x → m x = start x) : Fetches p lib H I m depth fee most method obj answer :=
  fun s out enter => h s out (enter.since same)

/-- The arguments stay valid while the inputs keep their values. -/
theorem Given.now (h : Given p lib H I start e fee most tx itab obj method answer outs)
    (same : ∀ x, I x → m x = start x) :
    Given p lib H I m e fee most tx itab obj method answer outs := by
  have byte : ∀ x, p.readable x ∧ I x → m x = start x := fun x mem => same x mem.2
  have body : TxRead.body m tx = TxRead.body start tx := h.whole.spans.body byte
  exact {
    user := h.user
    code := ⟨h.code.1, h.code.2.1, fun i hi =>
      (same _ (h.code.2.1.2 i hi)).trans (h.code.2.2 i hi)⟩
    barrier := ⟨h.barrier.1, (TxRead.Spans.keep byte h.barrier.1).trans h.barrier.2⟩
    whole := ⟨h.whole.spans.kept byte, h.whole.full.kept byte h.whole.spans, by
      rw [body]
      exact h.whole.short⟩
    some := h.some
    slot := ⟨h.slot.1, (TxRead.Spans.keep byte h.slot.1).trans h.slot.2.1, h.slot.2.2⟩
    fetches := h.fetches.now same
    found := by
      rw [body]
      exact h.found }

end FetchAll

end X86

end BtcLean.Impl.ISA
