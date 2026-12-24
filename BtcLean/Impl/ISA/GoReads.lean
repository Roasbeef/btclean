import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.Spend.BodyAligned

/-!
  # A transaction as the input of a Go routine

  A transaction consists of many slices. Each of them is an input of the
  routine that reads it.

  Checked claims:
  * Every slice of such a transaction is an input of the routine.
  * It is also one for the callees of the routine.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Spend.TxRead (Spans)

/-- A byte that a routine with the stack area `a` can read, and that its calls
leave alone. -/
def Reads (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (x : Word) : Prop :=
  p.readable x ∧ H.Safe a.sp m x ∧ a.Off x

variable {p : Permissions} {H : GoHeap} {a : StackArea} {m heap : Memory} {src tx : Word}
  {n k d top cost : Nat}

/-- A range of such bytes is a slice of the routine. -/
theorem Reads.source (h : Span (Reads p H a m) src n) : Source p H a m src n :=
  ⟨h.mono fun _ r => r.1, h.mono fun _ r => r.2.1, h.mono fun _ r => r.2.2⟩

/-- A slice of the routine consists of such bytes. -/
theorem Source.reads (h : Source p H a m src n) : Span (Reads p H a m) src n :=
  ⟨h.1.1, fun i hi => ⟨h.1.2 i hi, h.2.1.2 i hi, h.2.2.2 i hi⟩⟩

/-- A callee can read the byte too. -/
theorem Reads.callee {x : Word} (h : Reads p H a m x) (held : StackArea.Held p H a)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) : Reads p H (a.callee k d top) m x :=
  ⟨h.1, held.safe h.2.1 (by omega), held.off_callee h.2.2 deep fits⟩

/-- The byte can still be read after some steps. -/
theorem Reads.grown {x : Word} (h : Reads p H a m x) (e : H.Grown cost m heap) :
    Reads p H a heap x := ⟨h.1, h.2.1.grown e, h.2.2⟩

/-- The slices of a transaction with a weaker property. -/
theorem _root_.BtcLean.Impl.ISA.Spend.TxRead.Spans.mono {P Q : Word → Prop} (h : Spans P m tx)
    (weaker : ∀ x, P x → Q x) : Spans Q m tx where
  header := h.header.mono weaker
  ins := h.ins.mono weaker
  outs := h.outs.mono weaker
  input j hj := (h.input j hj).mono weaker
  output j hj := (h.output j hj).mono weaker
  unlock j hj := (h.unlock j hj).mono weaker
  lock j hj := (h.lock j hj).mono weaker

end BtcLean.Impl.ISA
