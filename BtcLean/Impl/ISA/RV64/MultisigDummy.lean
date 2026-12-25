import BtcLean.Impl.ISA.RV64.MultisigSeat

/-!
  # The extra item of the RV64 OP_CHECKMULTISIG opcode

  btcd tests NULLDUMMY before it looks at a signature.

  Checked claims:
  * The opcode goes on if NULLDUMMY is off or the extra item is empty.
  * Otherwise it returns a script error.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

/-- NULLDUMMY is off or the extra item is empty. -/
theorem passDummy {word0 len : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (fine : r 13 = 0)
    (size : r 11 = len) (self : readLE m (sp + 640) 8 = vm) (flags : readLE m vm 4 = word0)
    (pass : word0 &&& 2 = 0 ∨ len = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1192, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1278 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = vm ∧ t.mem = m) := by
  enter_piece 1192 26
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_block mapped
  piece_run [self]
  refine ⟨slot_first 4 seat.engine seat.lined (by decide) (by decide), ?_⟩
  simp only [flags]
  by_cases zero : word0 &&& 2 = 0
  · rw [ite_eq_left (by simpa using zero)]
    subst eq
    exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl⟩
  obtain rfl := pass.resolve_left zero
  rw [ite_eq_right (by simpa using zero)]
  rv_block mapped
  rw [ite_eq_left (by rw [size]; decide)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl⟩

/-- NULLDUMMY rejects the extra item. The opcode builds a script error. -/
theorem blameDummy {word0 len : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (fine : r 13 = 0)
    (size : r 11 = len) (self : readLE m (sp + 640) 8 = vm) (flags : readLE m vm 4 = word0)
    (on : word0 &&& 2 ≠ 0) (some : len ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1192, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1216 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.mem = m) := by
  enter_piece 1192 26
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_block mapped
  piece_run [self]
  refine ⟨slot_first 4 seat.engine seat.lined (by decide) (by decide), ?_⟩
  simp only [flags]
  rw [ite_eq_right (by simpa using on)]
  rv_block mapped
  rw [ite_eq_right (by rw [size]; simpa using some)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
