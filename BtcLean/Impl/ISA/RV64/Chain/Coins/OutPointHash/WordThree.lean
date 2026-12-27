import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Guarded
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Mixing
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Words

/-!
# The rounds for the third word of an outpoint hash

Checked claims:

* `leads_threeA`, `leads_threeB`: the function finishes the third word and loads the next one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.SipHash
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}
  {o : OutPoint} {s : State} {d : Word}

set_option maxRecDepth 65536 in
/-- The first round. -/
theorem leads_threeA (site : HashSite p r o m) (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27] [14, 10, 28, 15] r s
      [(29, s.v3 <<< 16), (17, d), (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 646#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 762#64) fun w fin => fin = heap ∧
        Mixing [3, 4, 13, 20, 21, 22, 23, 24, 25, 26, 27] [6, 15, 16, 10] r s.round
        [(28, readLE m (r 12 + 24#64) 1),
          (19, readLE m (r 12 + 25#64) 1),
          (18, readLE m (r 12 + 26#64) 1),
          (9, readLE m (r 12 + 27#64) 1),
          (8, readLE m (r 12 + 28#64) 1),
          (7, readLE m (r 12 + 29#64) 1),
          (5, readLE m (r 12 + 30#64) 1),
          (31, readLE m (r 12 + 31#64) 1),
          (17, d), (11, cell)] w) := by
  obtain ⟨link, stack, shown, bytes, vout, apart⟩ := site
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, e0, word, guardAt, -⟩ := regs
  have changes := saved.changes
  have code' := saved.code .outPointHash
  rv_run code' 762
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, trivial⟩
  all_goals rv_mix

set_option maxRecDepth 65536 in
/-- The second round. The next word of the message comes in. -/
theorem leads_threeB (site : HashSite p r o m) (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 13, 20, 21, 22, 23, 24, 25, 26, 27] [6, 15, 16, 10] r s
      [(28, readLE m (r 12 + 24#64) 1),
          (19, readLE m (r 12 + 25#64) 1),
          (18, readLE m (r 12 + 26#64) 1),
          (9, readLE m (r 12 + 27#64) 1),
          (8, readLE m (r 12 + 28#64) 1),
          (7, readLE m (r 12 + 29#64) 1),
          (5, readLE m (r 12 + 30#64) 1),
          (31, readLE m (r 12 + 31#64) 1),
          (17, d), (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 762#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 890#64) fun w out => HashGuarded p lib cell r m out ∧
        Mixing [3, 4, 13, 20, 21, 22, 23, 24, 25, 26, 27] [10, 6, 14] r
        ((s.round.behind d).before (readLE m (r 12 + 24#64) 8))
        [(12, (s.round.behind d).v0 + s.round.v1), (16, readLE m (r 12 + 24#64) 8), (11, cell)] w)
          := by
  obtain ⟨link, stack, shown, bytes, vout, apart⟩ := site
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, b0, b1, b2, b3, b4, b5, b6, b7, word, guardAt, -⟩ := regs
  obtain ⟨⟨host, code, s1, s8, s9, s18, s19, changes⟩, sg⟩ := saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .outPointHash
  rv_run code' 824
  refine leads_pause (known := fun out => HashGuarded p lib cell r m out ∧
    readLE out (r 2 - 88#64) 8 = readLE m (r 12 + 24#64) 8) ⟨⟨⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact⟩, ?_⟩ ?_
  · apply read_ones <;> rv_fact <;> exact byte_again _ _
  rintro out ⟨now, read⟩
  clear code' code host s1 s8 s9 s18 s19 sg changes slotValue
  have code' := now.code .outPointHash
  rv_run code' 890
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨now, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, trivial⟩
  all_goals rv_mix

end BtcLean.Impl.ISA.RV64.Chain
