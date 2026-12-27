import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Guarded
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Mixing
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Words

/-!
# The rounds for the first word of an outpoint hash

Checked claims:

* `leads_wordOne`: the function finishes the first word and loads the second one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.SipHash
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}
  {o : OutPoint} {s : State} {d0 : Word}

set_option maxRecDepth 65536 in
/-- The first round. -/
theorem leads_oneA (site : HashSite p r o m) (saved : HashSaved p lib cell r m heap)
    (regs : Mixing [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27] [15, 11, 14, 6] r s
      [(28, s.v3 <<< 16), (16, d0)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 128#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 250#64) fun w out => out = heap ∧
        Mixing [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27] [17, 14, 6, 10] r s.round
        [(19, s.round.v3 <<< 16), (18, readLE m (r 12 + 8#64) 1),
          (9, readLE m (r 12 + 9#64) 1), (8, readLE m (r 12 + 10#64) 1),
          (7, readLE m (r 12 + 11#64) 1), (5, readLE m (r 12 + 12#64) 1),
          (31, readLE m (r 12 + 13#64) 1), (30, readLE m (r 12 + 14#64) 1),
          (29, readLE m (r 12 + 15#64) 1), (11, cell), (16, d0)] w) := by
  obtain ⟨link, stack, shown, bytes, vout, apart⟩ := site
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, high, first, -⟩ := regs
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  have code' := saved.code .outPointHash
  rv_run code' 250
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rv_mix
  · rv_mix
  · rv_mix
  · rv_mix
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    on_goal 10 => rv_fact
    all_goals
      have changes := saved.changes
      rv_mix

set_option maxRecDepth 65536 in
/-- The second round. The next word of the message comes in. -/
theorem leads_oneB (site : HashSite p r o m) (saved : HashSaved p lib cell r m heap)
    (regs : Mixing [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27] [17, 14, 6, 10] r s
      [(19, s.v3 <<< 16), (18, readLE m (r 12 + 8#64) 1),
          (9, readLE m (r 12 + 9#64) 1), (8, readLE m (r 12 + 10#64) 1),
          (7, readLE m (r 12 + 11#64) 1), (5, readLE m (r 12 + 12#64) 1),
          (31, readLE m (r 12 + 13#64) 1), (30, readLE m (r 12 + 14#64) 1),
          (29, readLE m (r 12 + 15#64) 1), (11, cell), (16, d0)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 250#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 390#64) fun w out => HashGuarded p lib cell r m out ∧
        Mixing [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27] [15, 14, 29, 10] r
        ((s.round.behind d0).before (readLE m (r 12 + 8#64) 8))
        [(6, readLE m (r 12 + 8#64) 8), (11, cell)] w) := by
  obtain ⟨link, stack, shown, bytes, vout, apart⟩ := site
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, high, b0, b1, b2, b3, b4, b5, b6, b7, at_, first, -⟩ := regs
  obtain ⟨host, code, s1, s8, s9, s18, s19, changes⟩ := saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .outPointHash
  rv_run code' 306
  refine leads_pause (known := fun out => HashGuarded p lib cell r m out ∧
    readLE out (r 2 - 72#64) 8 = readLE m (r 12 + 8#64) 8) ⟨⟨⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact⟩, ?_⟩ ?_
  · apply read_ones <;> rv_fact <;> exact byte_again _ _
  rintro out ⟨now, read⟩
  clear code' code host s1 s8 s9 s18 s19 changes slotValue
  have code' := now.code .outPointHash
  rv_run code' 390
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨now, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, trivial⟩
  all_goals rv_mix

end BtcLean.Impl.ISA.RV64.Chain
