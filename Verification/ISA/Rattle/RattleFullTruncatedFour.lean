import RattleFullTruncated
import BtcLean.Impl.ISA.Spend.FullTruncatedFour

/-!
  # Rattle on the x86-64 Core state in the four-way rejection

  Every checked step agrees with the deterministic step function.
  Two checked traces from the same entry must therefore be comparable.
  Neither can extend the other after returning to the caller, whose
  address is outside the executable region.

  Checked claims:
  * Rattle reaches the exact terminal state supplied by Full.Outcome.
  * The four observed returns and the 54 processor cycles share the
    same Core x86-64 terminal state.
-/

namespace BtcLean.Impl.ISA.X86.Rattle.FullTruncated

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {tail : List UInt8} {op : UInt8}
  {s t u : State}

private theorem terminal (path : CheckedTrace permissions s t) (pc : s.pc = 0x5000) :
    s = t := by
  rcases Relation.ReflTransGen.cases_head path with eq | ⟨_, step, _⟩
  · exact eq
  obtain ⟨_, _, _, len, ex, _⟩ := step
  have code : permissions.executable s.pc := by simpa using (ex.2 0 len).2
  rw [pc] at code
  exact False.elim ((by decide : ¬0x50000 ≤ (0x5000 : BitVec 64).toNat) code.1)

/-- Checked traces from the same entry with the supplied return PC
end in exactly the same state, including flags and memory. -/
theorem terminal_unique (left : CheckedTrace permissions s t)
    (right : CheckedTrace permissions s u) (pc : t.pc = 0x5000) (other : u.pc = 0x5000) :
    t = u := by
  have single : Relator.RightUnique (CheckedStep permissions) := by
    intro _ _ _ a b
    exact Option.some.inj (a.step_eq.symm.trans b.step_eq)
  rcases Relation.ReflTransGen.total_of_right_unique single left right with path | path
  · exact terminal path pc
  exact (terminal path other).symm

/-- The selected outcome fixes the entire x86-64 state returned by
the measured processor run. The same read failure and both returns
belong to that caller's checked execution. -/
theorem liftRun {flags : Script.Flags} {out : State}
    (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (checked : Full.Outcome flags tx i input coin out) :
    FullTruncatedOutcome flags tx i input coin out := by
  obtain ⟨_, _, _, path, ⟨_, _, before, _, step, rfl⟩, pc, _⟩ := id checked
  let supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have ctx := Full.context short small
  have link := (Full.original short small).2
  have safe := (Full.unlocking short small).reader.key.2.1
  obtain ⟨entry, test, failed, guard, result, run, reached⟩ :=
    retire_truncated_eval path ctx link safe
  obtain ⟨_, trace, _, last⟩ := reached.checked
  obtain ⟨ret, _, _, _, status, _⟩ := reached.readback
  have same := terminal_unique (before.tail step) (trace.tail last) pc ret
  have reported := status (by change (0x4000 : BitVec 64) ≠ 0; decide)
  refine ⟨checked, entry, test, failed, guard, ?_⟩
  rw [same]
  exact ⟨run, run.observe reported⟩

/-- All four public returns agree with scriptCheck. The same Core
x86-64 result occurs after the 54 processor cycles from the failed
reader test, for both tested processors and all initial flags. -/
theorem agree_four_of_weight (mr mx : Memory) (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (order : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 10000) (bad : Script.Token.read op tail = none)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (plain : coin.output.scriptPubKey.code.val.length ≠ 23) :
    let ok := Script.scriptCheck flags coins i tx
    ok = false ∧ ∃ rv x rc xc,
      Spend.Malformed.FourObserved mr mx flags tx i input coin rv x rc xc ∧
      FullTruncatedOutcome flags tx i input coin xc ∧
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok ∧
      (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  obtain ⟨no, rv, x, rc, xc, run, bits⟩ := Spend.Malformed.agree_four_of_weight mr mx flags
    weight member order selected spent sig short bad small plain
  exact ⟨no, rv, x, rc, xc, run, liftRun short small run.2.2, bits⟩

#assert_axioms terminal_unique
#assert_axioms liftRun
#assert_axioms agree_four_of_weight

end BtcLean.Impl.ISA.X86.Rattle.FullTruncated
