import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Guarded
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Mixing
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Words

/-!
# The rounds for the second word of an outpoint hash

Checked claims:

* `leads_twoA`, `leads_twoB`: the function finishes the second word and loads the next one.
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
theorem leads_twoA (site : HashSite p r o m) (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27] [15, 14, 29, 10] r s
      [(6, d), (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 390#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 508#64) fun w fin => fin = heap ∧
        Mixing [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27] [28, 10, 17, 16] r s.round
        [(18, readLE m (r 12 + 16#64) 1),
          (9, readLE m (r 12 + 17#64) 1),
          (8, readLE m (r 12 + 18#64) 1),
          (7, readLE m (r 12 + 19#64) 1),
          (5, readLE m (r 12 + 20#64) 1),
          (31, readLE m (r 12 + 21#64) 1),
          (30, readLE m (r 12 + 22#64) 1),
          (29, readLE m (r 12 + 23#64) 1),
          (6, d), (11, cell)] w) := by
  obtain ⟨link, stack, shown, bytes, vout, apart⟩ := site
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, word, guardAt, -⟩ := regs
  have changes := saved.changes
  have code' := saved.code .outPointHash
  rv_run code' 508
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, trivial⟩
  all_goals rv_mix

set_option maxRecDepth 65536 in
/-- The second round. The next word of the message comes in. -/
theorem leads_twoB (site : HashSite p r o m) (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27] [28, 10, 17, 16] r s
      [(18, readLE m (r 12 + 16#64) 1),
          (9, readLE m (r 12 + 17#64) 1),
          (8, readLE m (r 12 + 18#64) 1),
          (7, readLE m (r 12 + 19#64) 1),
          (5, readLE m (r 12 + 20#64) 1),
          (31, readLE m (r 12 + 21#64) 1),
          (30, readLE m (r 12 + 22#64) 1),
          (29, readLE m (r 12 + 23#64) 1),
          (6, d), (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 508#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 646#64) fun w out => HashGuarded p lib cell r m out ∧
        Mixing [3, 4, 12, 13, 20, 21, 22, 23, 24, 25, 26, 27] [14, 10, 28, 15] r
        ((s.round.behind d).before (readLE m (r 12 + 16#64) 8))
        [(29, ((s.round.behind d).before (readLE m (r 12 + 16#64) 8)).v3 <<< 16), (17, readLE m (r
          12 + 16#64) 8), (11, cell)] w) := by
  obtain ⟨link, stack, shown, bytes, vout, apart⟩ := site
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, b0, b1, b2, b3, b4, b5, b6, b7, word, guardAt, -⟩ := regs
  obtain ⟨⟨host, code, s1, s8, s9, s18, s19, changes⟩, sg⟩ := saved
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id host
  have code' := code .outPointHash
  rv_run code' 566
  refine leads_pause (known := fun out => HashGuarded p lib cell r m out ∧
    readLE out (r 2 - 80#64) 8 = readLE m (r 12 + 16#64) 8) ⟨⟨⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact⟩, ?_⟩ ?_
  · apply read_ones <;> rv_fact <;> exact byte_again _ _
  rintro out ⟨now, read⟩
  clear code' code host s1 s8 s9 s18 s19 sg changes slotValue
  have code' := now.code .outPointHash
  rv_run code' 646
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨now, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, trivial⟩
  all_goals rv_mix

end BtcLean.Impl.ISA.RV64.Chain
