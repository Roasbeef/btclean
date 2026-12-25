import BtcLean.Impl.ISA.RV64.MultisigSeat

/-!
  # How btcd's RV64 opcodeCheckMultiSig returns an error

  The opcode has five places that make a script error of their own: too many
  operations, a bad number of keys and a bad number of signatures. Five other
  places hand on the error of PopInt or nipN.

  Checked claims:
  * Each place that makes an error asks the runtime for its interface value and
    returns it. The error is not nil.
  * Each other place returns the error of the callee.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- From the offset `at_` the opcode stores a script error in its frame and asks
the runtime for the interface value. The call returns to the offset `link`, and
from there the opcode returns the error. -/
structure Blames (at_ link : Word) : Prop where
  /-- The call of the runtime. -/
  raises : ∀ {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}, Seat p sp vm m →
    r 2 = sp → CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + at_, r, m⟩ fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + link ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ScriptErrorTypeBase ∧ t.regs 11 = sp + 576 ∧
        ∃ code text size, t.mem = puts m sp [(576, 8, code), (584, 8, text), (592, 8, size)]
  /-- The return. -/
  leaves : ∀ {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm back : Word}, Seat p sp vm m →
    r 2 = sp → readLE m sp 8 = back → back &&& ~~~1 = back →
    RunToRet (some p) ⟨btcdRV64OpCheckMultiSigBase + link, r, m⟩ fun t =>
      t.pc = back ∧ t.regs 2 = sp + 600 ∧ t.regs 27 = r 27 ∧ t.regs 10 ≠ 0 ∧ t.mem = m
  /-- The return address of the call is even. -/
  even : (btcdRV64OpCheckMultiSigBase + link) &&& ~~~1 = btcdRV64OpCheckMultiSigBase + link

/-- From the offset `at_` the opcode returns the error in register `x`. -/
def Hands (at_ : Word) (x : Nat) : Prop :=
  ∀ {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm back : Word}, Seat p sp vm m →
    r 2 = sp → readLE m sp 8 = back → back &&& ~~~1 = back →
    RunToRet (some p) ⟨btcdRV64OpCheckMultiSigBase + at_, r, m⟩ fun t =>
      t.pc = back ∧ t.regs 2 = sp + 600 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r x ∧ t.mem = m

set_option hygiene false in
/-- Prove the facts about a place that makes an error. The numbers are the start
and the length of the region up to the call. -/
macro "blame_piece " start:num len:num : tactic => `(tactic| (
  refine ⟨fun seat stack => ?_, fun seat stack link even => ?_, by decide⟩
  · enter_piece $start $len
    piece_run []
    subst eq
    exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩
  have mapped := seat.image
  have ex : Need (some _) (fun p => TextAccess p btcdRV64OpCheckMultiSigBase
      btcdRV64OpCheckMultiSig.size) := Need.some.mpr seat.run
  rv_block mapped
  rw [stack, link]
  refine ⟨slot_first 8 seat.read seat.align (by decide) (by decide), even, rfl, trivial⟩))

/-- The script has more than 201 operations. -/
theorem blame_ops : Blames 202 242 := by blame_piece 202 40

/-- There are more than 20 keys. -/
theorem blame_many : Blames 262 300 := by blame_piece 262 38

/-- The number of keys is negative. -/
theorem blame_negative : Blames 320 358 := by blame_piece 320 38

/-- There are more signatures than keys. -/
theorem blame_more : Blames 788 826 := by blame_piece 788 38

/-- The number of signatures is negative. -/
theorem blame_below : Blames 846 886 := by blame_piece 846 40

/-- The extra item is not empty. -/
theorem blame_dummy : Blames 1216 1258 := by blame_piece 1216 42

set_option hygiene false in
/-- Prove that the opcode hands an error on. -/
macro "handover" : tactic => `(tactic| (
  intro p m r sp vm back seat stack link even
  have mapped := seat.image
  have ex : Need (some p) (fun p => TextAccess p btcdRV64OpCheckMultiSigBase
      btcdRV64OpCheckMultiSig.size) := Need.some.mpr seat.run
  rv_block mapped
  rw [stack, link]
  refine ⟨slot_first 8 seat.read seat.align (by decide) (by decide), even, rfl, trivial⟩))

/-- PopInt has failed for the number of keys. -/
theorem hands_total : Hands 378 11 := by handover

/-- nipN has failed for a key. -/
theorem hands_key : Hands 654 13 := by handover

/-- PopInt has failed for the number of signatures. -/
theorem hands_need : Hands 906 11 := by handover

/-- nipN has failed for a signature. -/
theorem hands_sig : Hands 1168 13 := by handover

/-- nipN has failed for the extra item. -/
theorem hands_dummy : Hands 1378 13 := by handover

end BtcLean.Impl.ISA.RV64.Multisig
