import BtcLean.Impl.ISA.RV64.WideInstruction
import BtcLean.Impl.ISA.HeapGrant

/-!
  # The room of an allocator for a smaller request

  Checked claims:
  * `room_less`: the room is enough for a smaller cost.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)

variable {ok : Word → Prop} {H : Heap ok} {m : Memory}

/-- The room is enough for a smaller cost. -/
theorem room_less {n total : Nat} (room : ∃ j, H.room m (j + total)) (le : n ≤ total) :
    ∃ j, H.room m (j + n) := by
  obtain ⟨j, all⟩ := room
  exact ⟨j + (total - n), by rwa [Nat.add_assoc, Nat.sub_add_cancel le]⟩

end BtcLean.Impl.ISA.RV64.Chain
