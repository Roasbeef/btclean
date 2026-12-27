import BtcLean.Impl.ISA.WireHolds
import BtcLean.Impl.ISA.X86.GoPush
import BtcLean.Impl.ISA.X86.WireServes

/-!
  # The writer and the buffer between two steps on x86-64

  Checked claims:
  * A callee sees the same writer and the same objects.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Wire (Port)

/-- The writer holds the bytes `msg`, and a routine with the stack area `a` may
write the objects of the port. -/
structure Desk (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (w : Port)
    (msg : List UInt8) (m : Memory) : Prop where
  /-- The method table is valid. -/
  table : w.Named p H m
  /-- The object behind the writer. -/
  sink : w.Holds p H a I msg m
  /-- The other objects. -/
  objects : ∀ o ∈ w.owns, GoOwned p H a I o.1 o.2 m
  /-- They do not meet the ranges behind the writer. -/
  clear : ∀ o ∈ w.owns, ∀ r ∈ w.parts m, DisjointRead o.1 o.2 r.1 r.2

namespace Desk

variable {p : Permissions} {H : GoHeap} {sp g base ret : Word} {depth top d k slots cost : Nat}
  {I J : Word → Prop} {start m heap : Memory} {w : Port} {msg : List UInt8} {u : State}
  {rs : List (Word × Nat)} {a : StackArea}

/-- An effect keeps the method table. -/
theorem named (h : w.Named p H m) (e : GoEffect p writerAssert H sp rs cost m heap) :
    w.Named p H heap := by
  obtain ⟨tab, o, owns, _ | ⟨fee, most⟩⟩ := w
  · exact e.tables _ h
  exact h

/-- The desk after steps that spare the ranges behind the writer. -/
theorem after (h : Desk p H a I w msg m) (e : GoEffect p writerAssert H a.sp rs cost m heap)
    (spare : ∀ r ∈ w.parts m, Clear rs r.1 r.2) :
    Desk p H a I w msg heap ∧ w.parts heap = w.parts m ∧ w.Took p H msg m heap := by
  obtain ⟨sink, same, took⟩ := h.sink.after e spare
  exact ⟨⟨named h.table e, sink, fun o one => (h.objects o one).after e.grown, by
    rw [same]
    exact h.clear⟩, same, took⟩

/-- The desk of a routine whose base lies `k` bytes lower. -/
theorem lower (h : Desk p H ⟨sp, depth, top⟩ I w msg m)
    (f : GoFrame p H ⟨sp, depth, top⟩ g J start m) (deep : k + d ≤ depth)
    (fits : slots ≤ k + top) : Desk p H ⟨sp - word k, d, slots⟩ I w msg m where
  table := h.table
  sink := h.sink.callee f deep fits
  objects o one := (h.objects o one).callee f deep fits
  clear := h.clear

/-- The CALL of a callee leaves the writer alone. -/
theorem pushed (h : Desk p H ⟨sp, depth, top⟩ I w msg m) (at_ : Enters base ret sp g m u)
    (f : GoFrame p H ⟨sp, depth, top⟩ g J start m) (deep : 8 ≤ depth) :
    Desk p H ⟨sp, depth, top⟩ I w msg u.mem ∧ w.parts u.mem = w.parts m ∧
      w.Took p H msg m u.mem :=
  h.after (at_.hidden f deep) fun _ _ _ mem => by cases mem

/-- The desk as a callee sees it. -/
theorem enter (h : Desk p H ⟨sp, depth, top⟩ I w msg m) (at_ : Enters base ret sp g m u)
    (f : GoFrame p H ⟨sp, depth, top⟩ g J start m) (deep : 8 + d ≤ depth)
    (fits : slots ≤ 8 + top) : Desk p H ⟨u.regs 4, d, slots⟩ I w msg u.mem := by
  rw [at_.1.stack]
  exact (h.pushed at_ f (by omega)).1.lower (at_.frame f (by omega)) (k := 8) deep fits

end Desk

end BtcLean.Impl.ISA.X86.Wire
