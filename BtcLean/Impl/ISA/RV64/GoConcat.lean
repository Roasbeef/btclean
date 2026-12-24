import BtcLean.Impl.ISA.RV64.GoConcatReply

/-!
  # The contract of runtime.concatstring2 on RV64

  Checked claims:
  * A run at the entry continues from every return of the contract.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- The runtime joins two strings in new memory. -/
structure Concats (p : Permissions) (lib : Library) (H : GoHeap) : Prop where
  /-- An admitted call may be made. -/
  ready : ∀ s, ConcatCall p s → H.charge ((s.regs 12).toNat + (s.regs 14).toNat) ≤ H.room s.mem →
    lib.ready s
  /-- It has a reply. -/
  some : ∀ s, ConcatCall p s → H.charge ((s.regs 12).toNat + (s.regs 14).toNat) ≤ H.room s.mem →
    ∃ t, lib.reply s t
  /-- Every reply returns to the caller. -/
  effect : ∀ s t, ConcatCall p s → lib.reply s t → t.pc = s.regs 1 ∧ ConcatReply H s t

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {s : State}

/-- A run at the entry of the concatenation continues from every return. -/
theorem Concats.enter (concats : Concats p lib H) (call : ConcatCall p s)
    (room : H.charge ((s.regs 12).toNat + (s.regs 14).toNat) ≤ H.room s.mem)
    (next : ∀ t, t.pc = s.regs 1 → ConcatReply H s t → Served p lib post t) :
    Served p lib post s :=
  .call (concats.ready s call room) (concats.some s call room) fun t reply =>
    next t (concats.effect s t call reply).1 (concats.effect s t call reply).2

end BtcLean.Impl.ISA.RV64
