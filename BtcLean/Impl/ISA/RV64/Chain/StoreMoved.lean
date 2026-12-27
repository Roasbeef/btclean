import BtcLean.Impl.ISA.RV64.Chain.BestStore

/-!
  # The storage of the best chain after some calls

  Checked claims:
  * `StoreMoved.refl`, `StoreMoved.trans`: the relation is a preorder.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

/-- The array of the view and the status bytes stay in their places. The set of changed nodes
and the coins may move. -/
structure StoreMoved (s s' : BestStore) : Prop where
  /-- The array. -/
  array : s'.array = s.array
  /-- Its room. -/
  room : s'.room = s.room
  /-- The status bytes. -/
  status : s'.status = s.status

variable {s s' s'' : BestStore}

/-- Nothing has moved. -/
theorem StoreMoved.refl : StoreMoved s s := ⟨rfl, rfl, rfl⟩

/-- Two stretches of a function. -/
theorem StoreMoved.trans (h : StoreMoved s s') (h' : StoreMoved s' s'') : StoreMoved s s'' :=
  ⟨h'.array.trans h.array, h'.room.trans h.room, h'.status.trans h.status⟩

end BtcLean.Impl.ISA.RV64.Chain
