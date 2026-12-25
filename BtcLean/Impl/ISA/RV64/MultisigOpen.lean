import BtcLean.Impl.ISA.RV64.MultisigSeat

/-!
  # The RV64 OP_CHECKMULTISIG opcode opens its frame and makes the key table

  btcd's opcodeCheckMultiSig pops the number of keys, adds it to the operation
  count and takes a table with one row for each key. One row fits the frame.
  A longer table comes from the Go runtime.

  Checked claims:
  * Each straight run of these instructions ends at the stated address, with
    the stated registers and memory.
  * A count of at most 20 keys passes both range checks.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

/-- A small count is the same number as a signed word. -/
theorem few_int {n : Word} (few : n.toNat ≤ 20) : n.toInt = n.toNat :=
  BitVec.toInt_eq_toNat_of_lt (by omega)

/-- A small count survives the cut to 32 bits. -/
theorem few_sext {n : Word} (few : n.toNat ≤ 20) : (n.truncate 32).signExtend 64 = n := by
  have : n ≤ 20#64 := few
  bv_decide

/-- The opcode opens its frame and asks for the number of keys. -/
theorem openFrame {back : Word} (seat : Seat p sp vm m) (stack : r 2 = sp + 600) (link : r 1 = back)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) (arg : r 14 = vm)
    (legacy : readLE m (vm + 424) 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase, r, m⟩ (fun t =>
      t.pc = btcdRV64StackPopIntBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 72 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧
        t.mem = puts m sp [(0, 8, back), (0, 8, back), (640, 8, vm), (352, 8, vm + 288)]) := by
  rw [show btcdRV64OpCheckMultiSigBase = btcdRV64OpCheckMultiSigBase + BitVec.ofNat 64 0 from rfl]
  enter_piece 0 72
  refine ⟨guard, ?_⟩
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  piece_run [link, arg, legacy]
  refine ⟨Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  piece_run [link, arg, legacy]
  subst eq
  exact ⟨_, .refl, rfl, rfl, by simp [put], rfl, rfl, rfl⟩

/-- The opcode tests the number of keys and counts them as operations. -/
theorem countKeys {n ops : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (value : r 10 = n)
    (fine : r 11 = 0) (few : n.toNat ≤ 20) (self : readLE m (sp + 640) 8 = vm)
    (old : readLE m (vm + 376) 8 = ops) (total : ops.toNat + n.toNat ≤ 201)
    (update : DataAccess p.writable (vm + 376) 8) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 72, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 144 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 12 = n ∧ t.regs 5 = vm ∧ t.mem = storeLE 8 m (vm + 376) (ops + n)) := by
  have int := few_int few
  enter_piece 72 126
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [int, decide_eq_true_eq]; simp; omega)]
  rv_block mapped
  simp only [value]
  rw [ite_eq_left (by simp only [int, decide_eq_true_eq]; simp)]
  rv_block mapped
  simp only [value, few_sext few, int]
  rw [ite_eq_right (by simp)]
  rv_block mapped
  simp only [int]
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  piece_run [self, old, value, few_sext few]
  refine ⟨Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide), ?_⟩
  refine putCode mapped ex update fun mapped => ?_
  have sum : (ops + n).toNat = ops.toNat + n.toNat := by rw [BitVec.toNat_add]; omega
  have wide : (ops + n).toInt = ops.toNat + n.toNat := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), sum]
    rfl
  rv_block mapped
  simp only [wide]
  rw [ite_eq_right (by simp; omega)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl⟩

/-- Up to one key fits the buffer in the frame. -/
theorem keysHere {n : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (value : r 12 = n)
    (few : n.toNat ≤ 1) (self : r 5 = vm) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 144, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 476 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = vm ∧ t.regs 6 = n ∧ t.regs 8 = 0 ∧ t.regs 9 = 0 ∧ t.regs 10 = sp + 552 ∧
        t.regs 12 = n ∧
        t.mem = puts m sp [(232, 8, n), (552, 8, 0), (560, 8, 0), (568, 8, 0)]) := by
  enter_piece 144 58
  piece_run [value]
  rw [ite_eq_right (by simp; omega)]
  rv_block mapped
  piece_run [value]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, self, value, rfl, rfl, rfl, value, rfl⟩

/-- For more keys the opcode asks the runtime for a table. -/
theorem keysAsk {n : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (value : r 12 = n)
    (many : 2 ≤ n.toNat) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 144, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 184 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ByteSliceTypeBase ∧
        t.regs 11 = 0 ∧ t.regs 12 = n ∧ t.mem = puts m sp [(232, 8, n)]) := by
  enter_piece 144 58
  piece_run [value]
  rw [ite_eq_left (by simp; omega)]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, value, rfl⟩

/-- The runtime has returned the table. -/
theorem keysMade {n : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (self : readLE m (sp + 640) 8 = vm) (count : readLE m (sp + 232) 8 = n) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 184, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 476 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = vm ∧ t.regs 6 = n ∧ t.regs 8 = 0 ∧ t.regs 9 = 0 ∧ t.regs 10 = r 10 ∧
        t.regs 12 = n ∧ t.mem = m) := by
  enter_piece 184 18
  piece_run [self, count]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
