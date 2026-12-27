import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Guarded
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Mixing
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Site

/-!
# The rounds for the fourth word of an outpoint hash

The last word has the number of the output and the length of the message in bytes.

Checked claims:

* `leads_fourA`, `leads_fourB`: the function finishes the fourth word and forms the last one.
* `last_bits`: the bits of the last word in a register.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.SipHash
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}
  {o : OutPoint} {s : State} {d : Word}

/-- The last word of the message for an outpoint: the number of the output, and the length
36 in the highest byte. -/
def lastWord (o : OutPoint) : Word := o.vout.toBitVec.setWidth 64 ||| 0x2400000000000000#64

/-- The last word in a register, from the sign-extended number of the output. -/
theorem last_bits : (BitVec.signExtend 64 o.vout.toBitVec) <<< 32 >>> 32 |||
    2594073385365405696#64 = lastWord o := by
  unfold lastWord
  bv_decide

set_option maxRecDepth 65536 in
/-- The first round. -/
theorem leads_fourA (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 13, 20, 21, 22, 23, 24, 25, 26, 27] [10, 6, 14] r s
      [(12, s.v0 + s.v1), (16, d), (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 890#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 974#64) fun w fin => fin = heap ∧
        Mixing [3, 4, 13, 20, 21, 22, 23, 24, 25, 26, 27] [14, 6, 10] r
        s.round [(15, s.round.v0 + s.round.v1), (16, d), (11, cell)] w) := by
  obtain ⟨kept, top, ⟨v1, v2, v3⟩, e0, e1, guardAt, -⟩ := regs
  have code' := saved.code .outPointHash
  rv_run code' 974
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, trivial⟩
  all_goals rv_mix

set_option maxRecDepth 65536 in
/-- The second round. The last word of the message comes in. -/
theorem leads_fourB (site : HashSite p r o m) (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 13, 20, 21, 22, 23, 24, 25, 26, 27] [14, 6, 10] r s
      [(15, s.v0 + s.v1), (16, d), (11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 974#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 1080#64) fun w fin => fin = heap ∧
        Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [6, 12, 15, 17] r
        ((s.round.behind d).before (lastWord o)) [(10, lastWord o), (11, cell)] w) := by
  obtain ⟨kept, top, ⟨v1, v2, v3⟩, e0, e1, guardAt, -⟩ := regs
  have vout := site.vout
  have code' := saved.code .outPointHash
  rv_run code' 1080
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, trivial⟩
  all_goals rv_mix
  all_goals rw [last_bits]

end BtcLean.Impl.ISA.RV64.Chain
