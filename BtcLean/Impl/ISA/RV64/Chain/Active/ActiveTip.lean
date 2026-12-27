import BtcLean.Impl.ISA.RV64.Chain.MostWork.SelectionAt
import BtcLean.Impl.ISA.RV64.Chain.Slices

/-!
  # The tip of the active chain in Core on RV64

  Checked claims:
  * `SelectionAt.tip`: the program finds the tip in front of the end of the active chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {ok : Word → Prop} {H : Heap ok} {S : Word × Nat} {K : ChainPlace}
  {V : ChainView} {k : Word} {m : Memory}

/-- The `Chainstate` has a pointer to the end of the active chain. The pointer in front of the end
is the tip `k`. -/
theorem SelectionAt.tip (h : SelectionAt p H S K V m) (last : V.active.getLast? = some k) :
    ∃ e, readLE m (K.state + 96#64) 8 = e ∧ e ≠ V.array ∧ Shown p.readable 8 (e - 8#64, 8) ∧
      readLE m (e - 8#64) 8 = k ∧ Apart S (e - 8#64, 8) := by
  rw [List.getLast?_eq_getElem?] at last
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp last
  have short := h.short
  have array := h.array
  have far := h.below.2.1
  have item := h.items _ _ last
  have place : V.array + BitVec.ofNat 64 (8 * V.active.length) - 8#64 =
      V.array + BitVec.ofNat 64 (8 * (V.active.length - 1)) := by
    rw [show 8 * V.active.length = 8 * (V.active.length - 1) + 8 by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  refine ⟨_, h.last, fun same => ?_, ?_, by rwa [place], ?_⟩
  · have := congrArg BitVec.toNat (add_eq_left.mp same)
    rw [BitVec.toNat_ofNat] at this
    change _ = 0 at this
    omega
  · rw [place]
    refine ⟨?_, array.read.field (8 * (V.active.length - 1)) 8 (by omega)⟩
    have := array.aligned
    dsimp only at this ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [place]
    exact far.mono_right (part_slice (by omega))

end BtcLean.Impl.ISA.RV64.Chain
