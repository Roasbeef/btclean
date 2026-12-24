import BtcLean.Impl.ISA.RV64.MultisigSeat

/-!
  # The RV64 OP_CHECKMULTISIG opcode takes the keys off the stack

  The loop calls nipN once for each key and puts the slice into the next row
  of the table.

  Checked claims:
  * Each straight run of these instructions ends at the stated address, with
    the stated registers and memory.
  * A row receives the three words of the slice.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

/-- The opcode saves the state of the first loop and asks for the next key. -/
theorem askKey {i n : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (idx : r 8 = i)
    (count : r 6 = n) (more : i.toInt < n.toInt) (pops : readLE m (sp + 352) 8 = vm + 288) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 476, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 502 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
        t.mem = puts m sp [(184, 8, r 9), (328, 8, r 10), (248, 8, i), (192, 8, r 12),
          (83, 1, r 7)]) := by
  enter_piece 476 26
  piece_run [idx, count]
  rw [ite_eq_right (by simpa using more)]
  rv_block mapped
  piece_run [idx, count, pops]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl⟩

/-- The last key was taken. The opcode asks for the number of signatures. -/
theorem askNeed {i n : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (idx : r 8 = i)
    (count : r 6 = n) (last : n.toInt ≤ i.toInt) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 476, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 668 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.mem = puts m sp [(184, 8, r 9), (328, 8, r 10)]) := by
  enter_piece 476 8
  piece_run [idx, count]
  rw [ite_eq_left (by simpa using last)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl⟩

/-- The opcode calls PopInt for the number of signatures. -/
theorem popNeed (seat : Seat p sp vm m) (stack : r 2 = sp)
    (pops : readLE m (sp + 352) 8 = vm + 288) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 668, r, m⟩ (fun t =>
      t.pc = btcdRV64StackPopIntBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 674 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m) := by
  enter_piece 668 6
  piece_run [pops]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩

/-- The table has room for the next key. -/
theorem fitKey {len cap table : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (fine : r 13 = 0) (s184 : readLE m (sp + 184) 8 = len)
    (s192 : readLE m (sp + 192) 8 = cap) (s328 : readLE m (sp + 328) 8 = table)
    (room : (len + 1).toNat ≤ cap.toNat) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 502, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 610 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = len + 1 ∧ t.regs 6 = table ∧ t.regs 7 = cap ∧ t.regs 10 = r 10 ∧
        t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  enter_piece 502 26
  rw [ite_eq_right (by rw [fine]; decide)]
  rv_block mapped
  piece_run [s184, s192]
  rw [ite_eq_right (by simpa using room)]
  rv_block mapped
  piece_run [s184, s192, s328]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The opcode puts the key slice into the next row of the table. -/
theorem keepKey {row : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (at_ : 24 * r 5 + (-24 + r 6) = row)
    (write : Span p.writable row 24) (align : row.toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4)
    (off : readLE m btcdRV64Barrier 4 = 0)
    (far : DisjointRead row 24 btcdRV64Barrier 4) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 610, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 454 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧ t.regs 9 = row ∧
        t.regs 10 = r 10 ∧
        t.mem = puts m row [(8, 8, r 11), (16, 8, r 12)]) := by
  have shift (c : Word) : 24 * r 5 + (-24 + (r 6 + c)) = row + c := by
    rw [← at_]
    simp only [BitVec.add_assoc]
  enter_piece 610 26
  simp only [shift, store64]
  row_store write align
  simp only [at_, shift, store64]
  row_store write align
  have addr : site + (14#64 + (8179712 + 1072)) = btcdRV64Barrier := by subst eq; rfl
  have zero : readLE (storeLE 8 (storeLE 8 m (row + 8) (r 11)) (row + 16)
    (r 12)) btcdRV64Barrier 4 = 0 :=
    ((far.storeField 16 8 (by decide)).read_store _ _).trans
      (((far.storeField 8 8 (by decide)).read_store _ _).trans off)
  rw [addr, zero, ite_eq_left (by decide)]
  subst eq
  exact ⟨flag, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The opcode puts the address of the slice into the row and advances. -/
theorem nextKey {idx count : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (self : readLE m (sp + 640) 8 = vm)
    (s232 : readLE m (sp + 232) 8 = count) (s248 : readLE m (sp + 248) 8 = idx)
    (write : DataAccess p.writable (r 9) 8)
    (apart : DisjointRead (r 9) 8 sp 520) (high : DisjointRead (r 9) 8 (sp + 640) 8) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 454, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 476 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = vm ∧ t.regs 6 = count ∧ t.regs 8 = idx + 1 ∧ t.regs 9 = r 5 ∧ t.regs 10 = r 6 ∧
        t.regs 12 = r 7 ∧ t.mem = storeLE 8 m (r 9) (r 10)) := by
  have skip (off : Word) (fits : off.toNat + 8 ≤ 520) :
      readLE (storeLE 8 m (r 9) (r 10)) (sp + off) 8 = readLE m (sp + off) 8 := by
    have part := apart.field off.toNat 8 fits
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at part
    exact part.read_store m _
  enter_piece 454 22
  refine putCode mapped ex write fun mapped => ?_
  rv_block mapped 22
  piece_run [skip, high.read_store m, self, s232, s248]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
