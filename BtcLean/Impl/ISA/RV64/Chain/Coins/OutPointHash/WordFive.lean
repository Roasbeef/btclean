import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Guarded
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Mixing

/-!
# The rounds for the last word of an outpoint hash

Checked claims:

* `leads_fiveA`, `leads_fiveB`: the function finishes the last word and marks the end.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.SipHash
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}
  {o : OutPoint} {s : State} {d : Word}

set_option maxRecDepth 65536 in
/-- The first round for the last word. -/
theorem leads_fiveA (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [6, 12, 15, 17] r s
      [(10, d), (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 1080#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 1168#64) fun w fin => fin = heap ∧
        Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [14, 17, 13, 12] r
        s.round [(10, d), (11, cell)] w) := by
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, e0, guardAt, -⟩ := regs
  have code' := saved.code .outPointHash
  rv_run code' 1168
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, trivial⟩
  all_goals rv_mix

set_option maxRecDepth 65536 in
/-- The second round for the last word, and the mark for the end. -/
theorem leads_fiveB (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [14, 17, 13, 12] r s
      [(10, d), (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 1168#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 1262#64) fun w fin => fin = heap ∧
        Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [10, 15, 17, 14] r
        (s.round.behind d).close [(11, cell)] w) := by
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, e0, guardAt, -⟩ := regs
  have code' := saved.code .outPointHash
  rv_run code' 1262
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, trivial⟩
  all_goals rv_mix

end BtcLean.Impl.ISA.RV64.Chain
