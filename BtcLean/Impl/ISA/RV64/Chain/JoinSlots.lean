import BtcLean.Impl.ISA.RV64.Chain.HoldSite
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # The local variables of btcd's maybeAcceptBlock

  Checked claims:
  * `joinFrame_split`: the parts of the frame that the notification uses, and the other parts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The function owns its frame, its spill area, the words that remember a checkpoint and the
lock of the BlockChain. -/
abbrev joinFrame (H : HoldSite) : List (Word × Nat) :=
  [(H.sp, 136), (H.sp + 144#64, 24), (H.b + 240#64, 16), (H.b + 124#64, 24)]

/-- The ranges that the notification leaves alone. -/
abbrev joinLeft (H : HoldSite) : List (Word × Nat) :=
  [(H.sp, 8), (H.sp + 24#64, 112), (H.sp + 144#64, 24), (H.b + 240#64, 16)]

/-- The frame without the two words for the arguments. -/
theorem joinFrame_split {H : HoldSite} : ∀ r ∈ joinFrame H, ∀ x, Hits r x →
    ∃ u ∈ [(H.sp + 8#64, 16), (H.b + 124#64, 24)] ++ joinLeft H, Hits u x := by
  have halves {sp x : Word} (hit : Hits (sp, 136) x) :
      Hits (sp, 8) x ∨ Hits (sp + 8#64, 16) x ∨ Hits (sp + 24#64, 112) x := by
    simp only [Hits] at hit ⊢
    bv_omega
  refine List.forall_mem_cons.mpr ⟨fun x hit => ?_, List.forall_mem_cons.mpr
    ⟨fun x hit => ⟨_, by simp, hit⟩, List.forall_mem_cons.mpr ⟨fun x hit => ⟨_, by simp, hit⟩,
      List.forall_mem_singleton.mpr fun x hit => ⟨_, by simp, hit⟩⟩⟩⟩
  rcases halves hit with h | h | h
  all_goals exact ⟨_, by simp, h⟩

/-- These local variables do not change. The return address is `back`. The BlockChain is at `b`
and the block at `x`. The flags are `g`. -/
structure JoinSlots (sp back b x g : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m sp 8 = back
  /-- The BlockChain. -/
  chain : readLE m (sp + 144#64) 8 = b
  /-- The block. -/
  block : readLE m (sp + 152#64) 8 = x
  /-- The flags. -/
  flags : readLE m (sp + 160#64) 4 = g

end BtcLean.Impl.ISA.RV64.Chain
