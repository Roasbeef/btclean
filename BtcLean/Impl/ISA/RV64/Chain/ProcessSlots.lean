import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.HoldSite
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # The local variables of btcd's ProcessBlock

  Checked claims:
  * `processFrame_split`: the parts of the frame that a call with two arguments uses, and the
    other parts.
  * `ProcessSlots.same`: writes to other ranges keep the variables.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

/-- The function owns its frame, its spill area, the words that remember a checkpoint and the
lock of the BlockChain. -/
abbrev processFrame (H : HoldSite) : List (Word × Nat) :=
  [(H.sp, 216), (H.sp + 224#64, 24), (H.b + 240#64, 16), (H.b + 124#64, 24)]

/-- The ranges that a call with two arguments leaves alone. -/
abbrev processLeft (H : HoldSite) : List (Word × Nat) :=
  [(H.sp, 8), (H.sp + 24#64, 192), (H.sp + 224#64, 24), (H.b + 240#64, 16), (H.b + 124#64, 24)]

/-- The frame without the two words for the arguments. -/
theorem processFrame_split {H : HoldSite} : ∀ r ∈ processFrame H, ∀ x, Hits r x →
    ∃ u ∈ [(H.sp + 8#64, 16)] ++ processLeft H, Hits u x := by
  have halves {sp x : Word} (hit : Hits (sp, 216) x) :
      Hits (sp, 8) x ∨ Hits (sp + 8#64, 16) x ∨ Hits (sp + 24#64, 192) x := by
    simp only [Hits] at hit ⊢
    bv_omega
  refine List.forall_mem_cons.mpr ⟨fun x hit => ?_, List.forall_mem_cons.mpr
    ⟨fun x hit => ⟨_, by simp, hit⟩, List.forall_mem_cons.mpr ⟨fun x hit => ⟨_, by simp, hit⟩,
      List.forall_mem_singleton.mpr fun x hit => ⟨_, by simp, hit⟩⟩⟩⟩
  rcases halves hit with h | h | h
  all_goals exact ⟨_, by simp, h⟩

/-- These local variables do not change. The return address is `back`. The BlockChain is at `b`
and the block at `x`. The flags are `g`. The closure at `sp + 144` frees the lock, which is at
`b + 124`. -/
structure ProcessSlots (sp back b x g : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m sp 8 = back
  /-- The BlockChain. -/
  chain : readLE m (sp + 224#64) 8 = b
  /-- The block. -/
  block : readLE m (sp + 232#64) 8 = x
  /-- The flags. -/
  flags : readLE m (sp + 60#64) 4 = g
  /-- The pointer to the closure. -/
  closure : readLE m (sp + 208#64) 8 = sp + 144#64
  /-- The function of the closure. -/
  code : readLE m (sp + 144#64) 8 = 0x2ee0f0#64
  /-- The address of the lock. -/
  lock : readLE m (sp + 152#64) 8 = b + 124#64

/-- Writes to other ranges keep the variables. -/
theorem ProcessSlots.same {sp back b x g : Word} {m heap : Memory}
    (h : ProcessSlots sp back b x g m) (one : Same (sp, 8) m heap)
    (two : Same (sp + 144#64, 16) m heap) (three : Same (sp + 208#64, 8) m heap)
    (four : Same (sp + 224#64, 24) m heap) (five : Same (sp + 60#64, 4) m heap) :
    ProcessSlots sp back b x g heap where
  back := (one.read (by region)).trans h.back
  chain := (four.read (by region)).trans h.chain
  block := (four.read (by region)).trans h.block
  flags := (five.read (by region)).trans h.flags
  closure := (three.read (by region)).trans h.closure
  code := (two.read (by region)).trans h.code
  lock := (two.read (by region)).trans h.lock

end BtcLean.Impl.ISA.RV64.Chain
