import BtcLean.Impl.ISA.GoOwned

/-!
  # The slices and constants that a Go routine passes on

  A routine passes slices to its callees. The bytes are inputs of the routine
  or belong to one of its objects.

  Checked claims:
  * Both kinds of slices stay valid for a callee, also when its stack pointer
    is lower.
  * Constants keep their values during the whole routine.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Linked constants that a routine or its callees read. -/
def Constant (p : Permissions) (I : Word → Prop) (start : Memory) (t : Word × Array (BitVec 8)) :
    Prop := Span p.readable t.1 t.2.size ∧ Span I t.1 t.2.size ∧ Mapped t.1 t.2 start

/-- The slice at `src` lies in readable memory in use, outside the stack area. -/
def Source (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (src : Word) (n : Nat) :
    Prop := Span p.readable src n ∧ Span (H.Safe a.sp m) src n ∧ Span a.Off src n

variable {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {m start : Memory}
  {src g : Word} {n k d top : Nat}

/-- Constants are loaded during the whole routine. -/
theorem Constant.now {t : Word × Array (BitVec 8)} (h : Constant p I start t)
    (f : GoFrame p H a g I start m) : Mapped t.1 t.2 m := f.mapped h.2.1 h.2.2

/-- The inputs of a routine are slices for its callees. -/
theorem Source.input (f : GoFrame p H a g I start m) (read : Span p.readable src n)
    (span : Span I src n) : Source p H a m src n :=
  ⟨read, span.mono f.safe, span.mono f.off⟩

/-- An object of the routine is a slice for its callees. -/
theorem Source.owned (h : GoOwned p H a I src n m) : Source p H a m src n :=
  ⟨h.read, h.safe, h.off⟩

/-- A slice stays one for a callee. -/
theorem Source.callee (h : Source p H a m src n) (held : StackArea.Held p H a)
    (deep : k + d ≤ a.depth) (fits : top ≤ k + a.top) :
    Source p H (a.callee k d top) m src n :=
  ⟨h.1, h.2.1.mono fun _ s => held.safe s (by omega),
    h.2.2.mono fun _ s => held.off_callee s deep fits⟩

/-- A slice stays one for a callee at the same stack pointer. -/
theorem Source.enter (h : Source p H a m src n) (f : GoFrame p H a g I start m)
    (deep : d ≤ a.depth) (fits : top ≤ a.top) : Source p H ⟨a.sp, d, top⟩ m src n := by
  have c := h.callee f.held (k := 0) (d := d) (top := top) (by omega) (by omega)
  rwa [show a.callee 0 d top = ⟨a.sp, d, top⟩ from
    congrArg (fun b => (⟨b, d, top⟩ : StackArea)) (BitVec.sub_zero _)] at c

end BtcLean.Impl.ISA
