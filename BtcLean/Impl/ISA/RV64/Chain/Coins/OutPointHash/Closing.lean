import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Guarded
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Mixing

/-!
# The rounds after the message of an outpoint hash

Checked claims:

* `leads_endA`, `leads_endB`, `leads_endC`: three of the four rounds.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.SipHash
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}
  {o : OutPoint} {s : State} {d : Word}

set_option maxRecDepth 65536 in
/-- The first round after the message. -/
theorem leads_endA (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [10, 15, 17, 14] r s [(11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 1262#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 1346#64) fun w fin => fin = heap ∧
        Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [13, 15, 12, 16] r s.round
          [(17, s.round.v3 <<< 16), (11, cell)] w) := by
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, guardAt, -⟩ := regs
  have code' := saved.code .outPointHash
  rv_run code' 1346
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, trivial⟩
  all_goals rv_mix

set_option maxRecDepth 65536 in
/-- The second round. -/
theorem leads_endB (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [13, 15, 12, 16] r s [(17, s.v3 <<< 16),
    (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 1346#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 1426#64) fun w fin => fin = heap ∧
        Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [14, 15, 13, 16] r s.round
          [(17, s.round.v3 <<< 16), (11, cell)] w) := by
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, e0, guardAt, -⟩ := regs
  have code' := saved.code .outPointHash
  rv_run code' 1426
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, trivial⟩
  all_goals rv_mix

set_option maxRecDepth 65536 in
/-- The third round. -/
theorem leads_endC (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [14, 15, 13, 16] r s [(17, s.v3 <<< 16),
    (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 1426#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 1502#64) fun w fin => fin = heap ∧
        Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [10, 15, 14, 16] r s.round
          [(11, cell)] w) := by
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, e0, guardAt, -⟩ := regs
  have code' := saved.code .outPointHash
  rv_run code' 1502
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, trivial⟩
  all_goals rv_mix

end BtcLean.Impl.ISA.RV64.Chain
