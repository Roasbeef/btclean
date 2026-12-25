import BtcLean.Impl.ISA.RV64.MultisigOpen

/-!
  # The RV64 OP_CHECKMULTISIG opcode takes the signatures off the stack

  The opcode pops the number of signatures and takes a table of pointers. Four
  pointers fit the frame. A longer table comes from the Go runtime. The loop
  calls nipN once for each signature. After it, the opcode pops the extra item.

  Checked claims:
  * Each straight run of these instructions ends at the stated address, with
    the stated registers and memory.
  * A count that is not larger than the number of keys passes both checks.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

/-- The opcode tests the number of signatures. -/
theorem countSigs {n k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (value : r 10 = k)
    (fine : r 11 = 0) (le : k.toNat ≤ n.toNat) (few : n.toNat ≤ 20)
    (s232 : readLE m (sp + 232) 8 = n) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 674, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 724 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 12 = k ∧ t.regs 5 = n ∧ t.mem = m) := by
  have int := few_int few
  have inner := few_int (le.trans few)
  have sext := few_sext (le.trans few)
  enter_piece 674 50
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [inner, decide_eq_true_eq]; simp; omega)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [inner, decide_eq_true_eq]; simp)]
  rv_block mapped
  simp only [value, sext, inner]
  rw [ite_eq_right (by simp)]
  rv_block mapped
  piece_run [value, sext, s232]
  rw [ite_eq_right (by simp [int, inner]; omega)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl⟩

/-- Up to four signatures fit the buffer in the frame. -/
theorem sigsHere {k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (value : r 12 = k)
    (few : k.toNat ≤ 4) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 724, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 938 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 6 = k ∧ t.regs 8 = 0 ∧ t.regs 9 = 0 ∧ t.regs 10 = sp + 520 ∧ t.regs 12 = k ∧
        t.mem = puts m sp [(224, 8, k), (520, 8, 0), (528, 8, 0), (536, 8, 0), (544, 8, 0)]) := by
  enter_piece 724 64
  piece_run [value]
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  piece_run [value]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, value, rfl, rfl, rfl, value, rfl⟩

/-- For more signatures the opcode asks the runtime for a table. -/
theorem sigsAsk {k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (value : r 12 = k)
    (many : 5 ≤ k.toNat) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 724, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 772 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ParsedSigPointerTypeBase ∧
        t.regs 11 = 0 ∧ t.regs 12 = k ∧ t.mem = puts m sp [(224, 8, k)]) := by
  enter_piece 724 64
  piece_run [value]
  rw [ite_eq_left (by simp; omega)]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, value, rfl⟩

/-- The runtime has returned the table. -/
theorem sigsMade {n k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (s232 : readLE m (sp + 232) 8 = n) (s224 : readLE m (sp + 224) 8 = k) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 772, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 938 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 6 = k ∧ t.regs 8 = 0 ∧ t.regs 9 = 0 ∧ t.regs 10 = r 10 ∧ t.regs 12 = k ∧
        t.mem = m) := by
  enter_piece 772 16
  piece_run [s232, s224]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The opcode saves the state of the second loop and asks for the next
signature. -/
theorem askSig {i k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (idx : r 8 = i)
    (count : r 6 = k) (more : i.toInt < k.toInt) (pops : readLE m (sp + 352) 8 = vm + 288) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 938, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 964 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
        t.mem = puts m sp [(288, 8, r 10), (128, 8, r 9), (136, 8, r 12), (240, 8, i),
          (83, 1, r 7)]) := by
  enter_piece 938 26
  piece_run [idx, count]
  rw [ite_eq_right (by simpa using more)]
  rv_block mapped
  piece_run [idx, pops]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl⟩

/-- The last signature was taken. The opcode asks for the extra item. -/
theorem askDummy {i k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (idx : r 8 = i)
    (count : r 6 = k) (last : k.toInt ≤ i.toInt) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 938, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1182 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.mem = puts m sp [(288, 8, r 10), (128, 8, r 9)]) := by
  enter_piece 938 26
  piece_run [idx, count]
  rw [ite_eq_left (by simpa using last)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

/-- The call of nipN for the extra item. -/
theorem nipDummy (seat : Seat p sp vm m) (stack : r 2 = sp)
    (pops : readLE m (sp + 352) 8 = vm + 288) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1182, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 1192 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧ t.mem = m) := by
  enter_piece 1182 10
  piece_run [pops]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl⟩

/-- The opcode saves the signature slice and asks for its record. -/
theorem askRecord (seat : Seat p sp vm m) (stack : r 2 = sp) (fine : r 13 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 964, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectTrampolineBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 986 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ParsedSigTypeBase ∧
        t.mem = puts m sp [(112, 8, r 12), (88, 8, r 11), (272, 8, r 10)]) := by
  enter_piece 964 22
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_block mapped
  piece_run []
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
