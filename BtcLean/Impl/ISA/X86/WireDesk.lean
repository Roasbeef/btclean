import BtcLean.Impl.ISA.GoSink
import BtcLean.Impl.ISA.X86.GoPush
import BtcLean.Impl.ISA.X86.WirePort

/-!
  # The writer and the buffer between two steps on x86-64

  Checked claims:
  * A callee sees the same writer and the same objects.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The digest holds the bytes `msg`, and a routine with the stack area `a` may
write the objects of the port. -/
structure Desk (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (w : Port)
    (msg : List UInt8) (m : Memory) : Prop where
  /-- The method table is valid. -/
  table : writerAssert.Table p H m w.tab
  /-- The digest. -/
  sink : GoSink p H a I w.digest msg m
  /-- The other objects. -/
  objects : ∀ o ∈ w.owns, GoOwned p H a I o.1 o.2 m
  /-- They do not meet the digest. -/
  clear : ∀ o ∈ w.owns, DisjointRead o.1 o.2 w.digest 120

namespace Desk

variable {p : Permissions} {H : GoHeap} {sp g base ret : Word} {depth top d k slots : Nat}
  {I J : Word → Prop} {start m : Memory} {w : Port} {msg : List UInt8} {u : State}

/-- The desk of a routine whose base lies `k` bytes lower. -/
theorem lower (h : Desk p H ⟨sp, depth, top⟩ I w msg m)
    (f : GoFrame p H ⟨sp, depth, top⟩ g J start m) (deep : k + d ≤ depth)
    (fits : slots ≤ k + top) : Desk p H ⟨sp - word k, d, slots⟩ I w msg m where
  table := h.table
  sink := ⟨h.sink.toGoOwned.callee f deep fits, h.sink.aligned, h.sink.stream⟩
  objects o one := (h.objects o one).callee f deep fits
  clear := h.clear

/-- The desk as a callee sees it. -/
theorem enter (h : Desk p H ⟨sp, depth, top⟩ I w msg m) (at_ : Enters base ret sp g m u)
    (f : GoFrame p H ⟨sp, depth, top⟩ g J start m) (deep : 8 + d ≤ depth)
    (fits : slots ≤ 8 + top) : Desk p H ⟨u.regs 4, d, slots⟩ I w msg u.mem where
  table := (at_.hidden f (by omega)).tables _ h.table
  sink := at_.sink f deep fits h.sink
  objects o one := at_.owned f deep fits (h.objects o one)
  clear := h.clear

end Desk

end BtcLean.Impl.ISA.X86.Wire
