import BtcLean.Impl.ISA.Core.StackItemsBacking

/-!
  # Extending a Core stack's protected storage

  Checked claims:
  * A fresh caller allocation leaves each earlier payload independent.
  * A nonempty first payload is outside all later ones.
-/

namespace BtcLean.Impl.ISA.Core.StackItems

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

variable {items rest : Items} {ptr array reader addr : Word}
  {bytes : List UInt8} {m out : Memory} {live more readable writable : Word → Prop}
  {n k : Nat}

/-- A fresh caller region remains separate from every stack allocation. -/
theorem Backed.extended (h : Backed live readable writable items)
    (fresh : Heap.Fresh (withItems live items) readable writable 0 0 addr n) :
    Backed (withRegion live addr n) readable writable items := by
  rw [← withItems_buffers] at fresh
  exact ⟨h.null, h.owned.extended fresh⟩

/-- A nonempty first payload is fresh outside the rest of the stack. -/
theorem Backed.head (h : Backed live readable writable ((ptr, bytes) :: rest))
    (pos : 0 < bytes.length) :
    Heap.Fresh (withItems live rest) readable writable 0 0 ptr bytes.length := by
  cases bytes with
  | nil => simp at pos
  | cons b bs =>
    rw [← withItems_buffers]
    exact h.owned.head.2

end BtcLean.Impl.ISA.Core.StackItems
