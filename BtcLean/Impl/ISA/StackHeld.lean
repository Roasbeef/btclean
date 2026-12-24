import BtcLean.Impl.ISA.StackArea

/-!
  # The permissions of a stack area

  A caller proves these facts once for its whole area. They do not depend on
  the memory.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace StackArea

/-- The facts about an area that do not depend on the memory. -/
structure Held (p : Permissions) (H : GoHeap) (a : StackArea) : Prop where
  /-- The area stays inside the goroutine's stack. -/
  deep : H.floor + a.depth ≤ a.sp.toNat
  /-- It can be written. -/
  write : Span p.writable (a.sp - word a.depth) (a.depth + a.top)
  /-- It can be read. -/
  read : Span p.readable (a.sp - word a.depth) (a.depth + a.top)
  /-- The runtime's records lie elsewhere. -/
  records : ∀ x, H.records x → a.Off x

end StackArea

end BtcLean.Impl.ISA
