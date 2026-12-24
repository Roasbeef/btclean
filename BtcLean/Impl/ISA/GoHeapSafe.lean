import BtcLean.Impl.ISA.GoHeapView

/-!
  # The bytes that a call into the Go runtime leaves alone

  The runtime may change its own records and the stack below the caller. A
  caller that keeps a value across an allocation shows that its bytes are of
  neither kind.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)

namespace GoHeap

variable {H : GoHeap} {m heap out : Memory} {sp a b x : Word} {n k cost more : Nat}

/-- A byte that a runtime call made at this stack pointer leaves alone. The
runtime may change its records and the unused stack below the caller. -/
structure Safe (H : GoHeap) (sp : Word) (m : Memory) (x : Word) : Prop where
  /-- The byte is in use. -/
  live : H.live m x
  /-- It is not a record of the runtime. -/
  user : ¬H.records x
  /-- It does not lie in the unused part of the stack. -/
  high : x.toNat < H.floor ∨ sp.toNat ≤ x.toNat

end GoHeap

end BtcLean.Impl.ISA
