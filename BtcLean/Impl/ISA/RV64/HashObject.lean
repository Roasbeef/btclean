import BtcLean.Impl.ISA.RV64.HashObjectCall
import BtcLean.Impl.ISA.RV64.HashObjectReply
import BtcLean.Impl.ISA.RV64.Served

/-!
  # The Go allocation of a 20-byte array called from RV64 code

  The contract covers the one call that OP_HASH160 makes.

  Checked claims:
  * From the entry of the allocation, a run continues from every return.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (State)

/-- The library serves the call when there is room for the new array. -/
structure CreatesHash (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, HashObjectCall p s → H.charge 20 ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, HashObjectCall p s → H.charge 20 ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns a fresh buffer. -/
  effect : ∀ s t, HashObjectCall p s → lib.reply s t → HashObjectReply p H s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}

/-- A run at the entry of the allocation continues from every return. -/
theorem CreatesHash.enter (make : CreatesHash p lib H) (call : HashObjectCall p s)
    (room : H.charge 20 ≤ H.room s.mem)
    (next : ∀ t, HashObjectReply p H s t → Served p lib post t) : Served p lib post s :=
  .call (make.ready s call room) (make.some s call room) fun t reply =>
    next t (make.effect s t call reply)

end BtcLean.Impl.ISA.RV64
