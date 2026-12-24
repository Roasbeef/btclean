import BtcLean.Impl.ISA.StackHeld

/-!
  # The runtime's knowledge of a stack area

  The runtime counts the area as in use, so that no new buffer overlaps it.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

namespace StackArea

/-- What the runtime knows about the area. -/
structure Used (H : GoHeap) (a : StackArea) (m : Memory) : Prop where
  /-- The frame and the argument slots are in use, and a runtime call leaves
  them alone. -/
  area : Span (H.Safe a.sp m) a.sp a.top
  /-- The whole stack counts as in use. -/
  whole : ∀ x : Word, H.floor ≤ x.toNat → x.toNat < a.sp.toNat → H.live m x

end StackArea

end BtcLean.Impl.ISA
