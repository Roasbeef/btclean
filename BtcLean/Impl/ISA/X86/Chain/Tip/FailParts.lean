import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyFrame

/-!
  # The frame of Core's `ConnectTip` on x86-64 while the program writes the log

  Checked claims:
  * `FailRegs`: the registers that the program keeps on this path.
  * `failRest`, `failOwn`: the parts of the frame with the strings of the block and the verdict.
  * `formOwn`: the parts with the message and the stream also.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers that the program keeps on this path: the stack pointer, the frame pointer, the
record that counts the references to the block, the address of the coin view and the direction
flag. -/
abbrev FailRegs (r : Nat → Word) (t : Word) (u : Nat → Word) : Prop :=
  u 4 = r 4 - 1480#64 ∧ u 5 = r 4 - 8#64 ∧ u 3 = t ∧ u 15 = r 4 - 520#64 ∧ Forward u

/-- The parts of the frame without the strings of the block and the verdict. -/
abbrev failRest (r : Nat → Word) : List (Word × Nat) :=
  [applyHash r, applyLow r, (r 4 - 1416#64, 128), applyText r, applyCopy r, (r 4 - 1128#64, 128),
    applyHead r, applyList r, (r 4 - 912#64, 8), applyStream r, (r 4 - 528#64, 8),
    (r 4 - 1048568#64, 2608)]

/-- The parts of the frame with the strings of the block and the verdict. -/
abbrev failOwn (r : Nat → Word) (nbs rbs : List (Word × Nat)) : List (Word × Nat) :=
  (applyName r :: nbs) ++ (applyReason r :: rbs) ++ failRest r

/-- The parts of the frame with the message, the stream and the strings. -/
abbrev formOwn (r : Nat → Word) (cs sbs nbs rbs : List (Word × Nat)) : List (Word × Nat) :=
  (applyCopy r :: cs) ++ (applyStream r :: sbs) ++ [applyHead r, applyList r] ++
    (applyName r :: nbs) ++ (applyReason r :: rbs) ++
      [applyHash r, applyLow r, (r 4 - 1416#64, 128), applyText r, (r 4 - 1128#64, 128),
        (r 4 - 912#64, 8), (r 4 - 528#64, 8), (r 4 - 1048568#64, 2608)]

/-- Prove that two lists of ranges have the same entries. -/
macro (name := failPermTactic) "fail_perm" : tactic => `(tactic|
  (dsimp only [formOwn, failOwn, failRest, applyRest, applyLow, applyHash, applyName,
     applyReason, applyText, applyCopy, applyHead, applyList, applyStream]
   simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe,
     ← Multiset.singleton_add, Multiset.coe_nil, add_zero, zero_add]
   ac_rfl))

end BtcLean.Impl.ISA.X86.Chain
