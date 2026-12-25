import BtcLean.Impl.ISA.HeapTrail

/-!
  # New blocks and older data

  Checked claims:
  * A block that was requested during a call overlaps nothing that was in
    use before the call and lies outside the bound on the changes.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- A new block overlaps nothing that was in use outside the bound. -/
theorem HeapTrail.apart {ok : Word → Prop} {H : Heap ok} {m heap : Memory}
    {rs news : List (Word × Nat)} {b r : Word × Nat} (h : HeapTrail H rs m heap news) (mem : b ∈
      news)
    (own : H.Owned m r.1 r.2) (gap : ∀ q ∈ rs, Apart q r) : Apart b r := by
  intro x hit other
  obtain ⟨q, mem', hit'⟩ := h.fresh b mem x hit (own.hit other)
  exact gap q mem' x hit' other

end BtcLean.Impl.ISA
