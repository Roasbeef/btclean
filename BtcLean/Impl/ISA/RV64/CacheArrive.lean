import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.RV64.HasherEnv

/-!
  # Short arrivals in the code of the signature cache on RV64

  Checked claims:
  * A point can be described by its own registers.
  * A block goes on after a store to the table for every memory that differs
    from the first one only in the stored bytes.
-/

namespace BtcLean.Impl.ISA.RV64.CacheTables

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open Eval.WitnessHash (codeAway)

variable {p : Permissions}

/-- The code reaches a point that is described by its own registers. -/
theorem arriveSelf {Q : (Nat → Word) → State → Prop} {pc : Word} {s : Nat → Word} {m : Memory}
    (h : Q s ⟨pc, s, m⟩) : CheckedArrives p ⟨pc, s, m⟩ (fun u => ∃ f, Q f u) :=
  ⟨_, .refl, s, h⟩

/-- A store to the table. The proof forgets the value. -/
theorem storeAway {post : State → Prop} {pc a v here : Word} {s : Nat → Word} {m : Memory}
    {n : Nat} {code : Array (BitVec 8)} (write : DataAccess p.writable a n)
    (text : Mapped here code m) (ex : TextAccess p here code.size)
    (run : ∀ heap, Changes [(a, n)] m heap → Mapped here code heap →
      CheckedArrives p ⟨pc, s, heap⟩ post) :
    DataAccess p.writable a n ∧ CheckedArrives p ⟨pc, s, storeLE n m a v⟩ post := by
  have keep : Changes [(a, n)] m (storeLE n m a v) := storeLE_changes
  refine ⟨write, run _ keep (keep.mapped (fun r mem => ?_) text)⟩
  obtain rfl := List.mem_singleton.mp mem
  exact codeAway write.2 ex.2

end BtcLean.Impl.ISA.RV64.CacheTables
