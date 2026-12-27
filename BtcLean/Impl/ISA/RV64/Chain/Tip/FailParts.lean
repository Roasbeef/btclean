import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyFrame

/-!
  # The frame of Core's `ConnectTip` on RV64 while the program writes the log

  Checked claims:
  * `FailRegs`: the registers that the program keeps on this path.
  * `failRest`, `failOwn`: the parts of the frame with the strings of the block and the verdict.
  * `formOwn`: the parts with the message and the stream also.
  * `LogNotes`: the four words that the program keeps for the call that writes the log.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers that the program keeps on this path. -/
abbrev FailRegs (r : Nat → Word) (t cell : Word) (u : Nat → Word) : Prop :=
  u 2 = r 2 - 1760#64 ∧ u 18 = t ∧ u 25 = cell ∧ Keeps [3, 4] u r

/-- The parts of the frame without the strings of the block and the verdict. -/
abbrev failRest (r : Nat → Word) : List (Word × Nat) :=
  [applyHash r, applyLow r, applyWords r, applyText r, applyCopy r, applyList r, applyStream r,
    (r 2 - 1168#64, 144), (r 2 - 1048576#64, 2336)]

/-- The parts of the frame with the strings of the block and the verdict. -/
abbrev failOwn (r : Nat → Word) (nbs rbs : List (Word × Nat)) : List (Word × Nat) :=
  (applyName r :: nbs) ++ (applyReason r :: rbs) ++ failRest r

/-- The parts of the frame with the message, the stream and the strings. -/
abbrev formOwn (r : Nat → Word) (cs sbs nbs rbs : List (Word × Nat)) : List (Word × Nat) :=
  (applyCopy r :: cs) ++ (applyStream r :: sbs) ++ [applyList r] ++ (applyName r :: nbs) ++
    (applyReason r :: rbs) ++
      [applyHash r, applyLow r, applyWords r, applyText r, (r 2 - 1168#64, 144),
        (r 2 - 1048576#64, 2336)]

/-- The four words for the call that writes the log. -/
def LogNotes (r : Nat → Word) (m : Memory) : Prop :=
  readLE m (r 2 - 1376#64) 8 = 10#64 ∧ readLE m (r 2 - 1368#64) 8 = 9679728#64 ∧
    readLE m (r 2 - 1360#64) 8 = 14#64 ∧ readLE m (r 2 - 1352#64) 8 = 9661104#64

/-- Prove that two lists of ranges have the same entries. -/
macro (name := failPermTactic) "fail_perm" : tactic => `(tactic|
  (dsimp only [formOwn, failOwn, failRest, applyRest, applyLow, applyWords, applyHash, applyName,
     applyReason, applyText, applyCopy, applyList, applyStream]
   simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe,
     ← Multiset.singleton_add, Multiset.coe_nil, add_zero, zero_add]
   ac_rfl))

end BtcLean.Impl.ISA.RV64.Chain
