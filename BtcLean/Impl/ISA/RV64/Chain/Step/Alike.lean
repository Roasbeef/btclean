import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainPlace
import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainView
import BtcLean.Impl.ISA.RV64.Chain.MostWork.BlockTree

/-!
  # Two states with the same candidates and the same failed blocks

  Checked claims:
  * `Alike.sound`: the two states agree which blocks have not failed and are stored.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The state `V'` has the candidates of the state `V`, in the same order. The status of each
entry has the same flags for a failed block, a failed ancestor and stored data. -/
structure Alike (K : ChainPlace) (V V' : ChainView) : Prop where
  /-- The candidates. -/
  tips : V'.tips.list.map V'.key = V.tips.list.map V.key
  /-- The flags. -/
  flags : ∀ e ∈ K.known, V'.status e &&& 104#64 = V.status e &&& 104#64

variable {K : ChainPlace} {V W X : ChainView} {e : Word}

/-- A state is like itself. -/
theorem Alike.refl : Alike K V V := ⟨rfl, fun _ _ => rfl⟩

/-- Two comparisons in a row. -/
theorem Alike.trans (h : Alike K V W) (k : Alike K W X) : Alike K V X :=
  ⟨k.tips.trans h.tips, fun e mem => (k.flags e mem).trans (h.flags e mem)⟩

private theorem masks {x y : Word} (h : x &&& 104#64 = y &&& 104#64) :
    x &&& 96#64 = y &&& 96#64 ∧ x &&& 8#64 = y &&& 8#64 := by
  constructor <;> bv_decide

/-- The states agree on the flags of a sound entry. -/
theorem Alike.sound (h : Alike K V W) (mem : e ∈ K.known) :
    Sound W.status e ↔ Sound V.status e := by
  obtain ⟨one, two⟩ := masks (h.flags e mem)
  rw [Sound, Sound, one, two]

end BtcLean.Impl.ISA.RV64.Chain
