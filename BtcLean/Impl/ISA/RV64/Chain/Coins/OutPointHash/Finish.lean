import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Guarded
import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Mixing

/-!
# The last round of an outpoint hash

Checked claims:

* `round_sum`: one word of the state cancels in the sum.
* `leads_endD`: the last round and the sum of the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.SipHash
open Wide

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory} {r u : Nat → Word}
  {o : OutPoint} {s : State} {d : Word}

/-- The sum of the state after a round, as the compiler has simplified it. -/
theorem round_sum (s : State) : s.round.sum = s.round.v1 ^^^ s.round.v2 ^^^
    (s.v3.rotateLeft 16 ^^^ (s.v2 + s.v3)).rotateLeft 21 := by
  have cancel (a b c d : Word) : a ^^^ b ^^^ c ^^^ (d ^^^ a) = b ^^^ c ^^^ d := by bv_decide
  exact cancel _ _ _ _

/-- The sum of the state after a round in the order of the machine code. -/
theorem round_added (s : State) {b c d : Word} (one : b = s.v1 >>> 51 ||| s.v1 <<< 13)
    (two : c = s.v3 >>> 48 ||| s.v3 <<< 16) (three : d = (b ^^^ s.v0 + s.v1) + (s.v2 + s.v3)) :
    ((c ^^^ s.v2 + s.v3) <<< 21 ||| (c ^^^ s.v2 + s.v3) >>> 43) ^^^ d ^^^
      ((b ^^^ s.v0 + s.v1) >>> 47 ||| (b ^^^ s.v0 + s.v1) <<< 17) ^^^
      (d >>> 32 ||| d <<< 32) = s.round.sum := by
  rw [round_sum]
  simp only [State.round, round_turns]
  rw [BitVec.or_comm (s.v1 <<< 13), BitVec.or_comm (s.v3 <<< 16), ← one, ← two,
    BitVec.add_comm (s.v2 + s.v3), ← three]
  generalize b ^^^ s.v0 + s.v1 = x
  generalize c ^^^ s.v2 + s.v3 = y
  bv_decide

set_option maxRecDepth 65536 in
/-- The last round and the sum. -/
theorem leads_endD (saved : HashGuarded p lib cell r m heap)
    (regs : Mixing [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] [10, 15, 14, 16] r s [(11, cell)] u) :
    Leads p lib ⟨coreRV64OutPointHashBase + 1502#64, u, heap⟩
      (Reached (coreRV64OutPointHashBase + 1566#64) fun w fin => fin = heap ∧
        Keeps [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] w r ∧ w 2 = r 2 - 96#64 ∧ w 11 = cell ∧
          w 10 ^^^ w 15 = s.round.sum) := by
  obtain ⟨kept, top, ⟨v0, v1, v2, v3⟩, guardAt, -⟩ := regs
  have code' := saved.code .outPointHash
  rv_run code' 1566
  refine name_regs fun w regs => ?_
  subst regs
  refine reached ⟨rfl, by rv_keeps, by rv_fact, by rv_fact, ?_⟩
  simp only [↓readPut]
  exact round_added s rfl rfl rfl

end BtcLean.Impl.ISA.RV64.Chain
