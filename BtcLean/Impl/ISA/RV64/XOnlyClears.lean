import BtcLean.Impl.ISA.RV64.XOnlyCall

/-!
  # The place of the object for the RV64 XOnlyPubKey constructor

  The object lies in the frame of the caller. Offsets from the stack
  pointer decide that it is apart from the frame of the constructor.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The ranges that the constructor and its calls may change. The object is
at offset `o` from the bottom of the constructor's frame. -/
abbrev ctorWrites (o : Word) : List (Word × Nat) := [(low.1, 49232), (o, 32)]

/-- The object lies above the frame of the constructor. -/
structure Clears (o : Word) : Prop where
  /-- It is clear of the frame and of the stack below it. -/
  under : ∀ i : Fin 32, 49232 ≤ (o + BitVec.ofNat 64 i.val - low.1).toNat
  /-- The frame is clear of it. -/
  slots : ∀ i : Fin 80, 32 ≤ (0#64 + BitVec.ofNat 64 i.val - o).toNat

instance (o : Word) : Decidable (Clears o) :=
  decidable_of_iff (_ ∧ _) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.under, h.slots⟩⟩

end BtcLean.Impl.ISA.RV64.XOnly
