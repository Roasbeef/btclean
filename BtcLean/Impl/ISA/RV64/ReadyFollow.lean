import BtcLean.Impl.ISA.RV64.TaprootReady

/-!
  # Parts of a routine in a row on RV64

  The proof of a long routine splits into parts. Each part can count its changes
  from its own start.

  Checked claims:
  * The changes of two parts in a row are the changes of the routine.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot.ReadyIn

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Segwit (Fields)

variable {p : Permissions} {H : GoHeap} {sp g a b : Word} {depth cost more top : Nat}
  {I : Word → Prop} {start first : Memory} {l l' : Fields} {s t : State} {area : List (Nat × Nat)}

/-- The current memory can serve as the first memory of the next part. -/
theorem restart (h : ReadyIn top area p H sp g depth I start first a l cost s) :
    ReadyIn top area p H sp g depth I start s.mem a l 0 s :=
  { h with locals := { h.locals with effect := .refl } }

/-- A part that started at the current memory continues the routine. -/
theorem follow (h : ReadyIn top area p H sp g depth I start first a l cost s)
    (k : ReadyIn top area p H sp g depth I start s.mem b l' more t) :
    ReadyIn top area p H sp g depth I start first b l' (cost + more) t :=
  { k with locals := { k.locals with effect := h.locals.effect.trans k.locals.effect } }

end BtcLean.Impl.ISA.RV64.Taproot.ReadyIn
