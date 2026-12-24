import BtcLean.Impl.ISA.RV64.GoTargetReply

/-!
  # The Go allocation of an empty script error called from RV64 code

  The instructions of runtime.newobject stay outside the proof. This contract
  takes their place.

  Checked claims:
  * A run at the entry of the allocation continues from every return.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- The library serves every allocation of an empty script error for which
there is room. -/
structure MakesTarget (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, TargetCall p s → H.charge 24 ≤ H.room s.mem → lib.ready s
  /-- It has a reply. -/
  some : ∀ s, TargetCall p s → H.charge 24 ≤ H.room s.mem → ∃ t, lib.reply s t
  /-- Every reply returns a new object. -/
  effect : ∀ s t, TargetCall p s → lib.reply s t → t.pc = s.regs 1 ∧ TargetReply p H s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}

/-- A run at the entry of the allocation continues from every return. -/
theorem MakesTarget.enter (make : MakesTarget p lib H) (call : TargetCall p s)
    (room : H.charge 24 ≤ H.room s.mem)
    (next : ∀ t, t.pc = s.regs 1 → TargetReply p H s t → Served p lib post t) :
    Served p lib post s :=
  .call (make.ready s call room) (make.some s call room) fun t reply =>
    next t (make.effect s t call reply).1 (make.effect s t call reply).2

end BtcLean.Impl.ISA.RV64
