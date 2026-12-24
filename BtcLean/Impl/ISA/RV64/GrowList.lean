import BtcLean.Impl.ISA.RV64.GrowListReply
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The RV64 contract for growing the script list

  The instructions of growslice stay outside the proof, and this contract takes
  their place. It covers one call: one more slice header behind a full list of
  two.

  Checked claims:
  * From the entry of growslice, a run continues from every return.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (State)

/-- The library serves the call when there is room for the new array. -/
structure GrowsList (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, GrowListCall p H s → H.charge 96 ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, GrowListCall p H s → H.charge 96 ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns the longer list. -/
  effect : ∀ s t, GrowListCall p H s → lib.reply s t → GrowListReply p H s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}

/-- A run at the entry of growslice continues from every return. -/
theorem GrowsList.enter (grow : GrowsList p lib H) (call : GrowListCall p H s)
    (room : H.charge 96 ≤ H.room s.mem)
    (next : ∀ t, GrowListReply p H s t → Served p lib post t) : Served p lib post s :=
  .call (grow.ready s call room) (grow.some s call room) fun t reply =>
    next t (grow.effect s t call reply)

end BtcLean.Impl.ISA.RV64
