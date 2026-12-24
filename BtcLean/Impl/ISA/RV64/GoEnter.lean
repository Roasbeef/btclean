import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.LegacySerializerImages
import BtcLean.Impl.ISA.RV64.Block
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The call of a Go library function from RV64 code

  A call that leaves the checked code enters a linked function with an even
  return link, enough stack and the goroutine in its register. The function
  may use the words above the stack pointer to spill its arguments. The first
of these words holds the caller's own link, and no callee writes it.
  After the return only the stack pointer and the goroutine register have
  known values, apart from the results.

  Checked claims:
  * A library that answers a call continues the run from every return.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry of a library function with `depth` bytes of stack and `slots`
bytes above the stack pointer. -/
structure GoEnter (p : Permissions) (H : GoHeap) (depth slots : Nat) (base : Word)
    (code : Array (BitVec 8)) (I : Word → Prop) (start : Memory) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = base
  /-- The entry bytes are loaded. -/
  loaded : Mapped base code s.mem
  /-- The return link is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The stack has room, and the inputs of the caller lie elsewhere. -/
  frame : GoFrame p H ⟨s.regs 2, depth, slots⟩ (s.regs 27) I start s.mem

/-- The control state after the return. -/
def Back (s t : State) : Prop :=
  t.pc = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27

/-- The library serves this call, and every reply has the stated result. -/
def Answers (lib : Library) (s : State) (result : State → Prop) : Prop :=
  lib.ready s ∧ (∃ t, lib.reply s t) ∧ ∀ t, lib.reply s t → result t

/-- Linked code that a routine runs. It is executable, it belongs to the
inputs, and its bytes are loaded. -/
def Linked (p : Permissions) (I : Word → Prop) (start : Memory) (t : Word × Array (BitVec 8)) :
    Prop := TextAccess p t.1 t.2.size ∧ Span I t.1 t.2.size ∧ Mapped t.1 t.2 start

/-- Linked constants that a routine or its callees read. -/
def Constant (p : Permissions) (I : Word → Prop) (start : Memory) (t : Word × Array (BitVec 8)) :
    Prop := Span p.readable t.1 t.2.size ∧ Span I t.1 t.2.size ∧ Mapped t.1 t.2 start

/-- The slice at `src` lies in readable memory in use, outside the stack area. -/
def Source (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (src : Word) (n : Nat) :
    Prop := Span p.readable src n ∧ Span (H.Safe a.sp m) src n ∧ Span a.Off src n

/-- The assertion of the digest type to io.Writer in DoubleHashRaw. -/
def writerAssert : GoAssert where
  cell := btcdRV64WriterAssertBase
  type := btcdRV64ShaDigestPointerTypeBase
  hash := 0xdd48ddc6
  write := btcdRV64ShaWriteBase

variable {p : Permissions} {lib : Library} {s : State} {result post : State → Prop}
  {H : GoHeap} {a : StackArea} {I : Word → Prop} {m start : Memory} {src g : Word} {n k d top : Nat}

/-- The run continues from every return. -/
theorem Answers.run (h : Answers lib s result) (next : ∀ t, result t → Served p lib post t) :
    Served p lib post s :=
  .call h.1 h.2.1 fun t reply => next t (h.2.2 t reply)

/-- Linked code is loaded during the whole routine. -/
theorem Linked.now {t : Word × Array (BitVec 8)} (h : Linked p I start t)
    (f : GoFrame p H a g I start m) : Mapped t.1 t.2 m := f.mapped h.2.1 h.2.2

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

end BtcLean.Impl.ISA.RV64
