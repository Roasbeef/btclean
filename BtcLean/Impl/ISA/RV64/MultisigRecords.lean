import BtcLean.Impl.ISA.RV64.MultisigSeat

/-!
  # The signature records of the RV64 OP_CHECKMULTISIG opcode

  For each signature the opcode takes a record of 32 bytes from the Go
  runtime. It holds the slice and two flags for the result of the parser.

  Checked claims:
  * Each straight run of these instructions ends at the stated address, with
    the stated registers and memory.
  * The record receives the three words of the slice, and the table its
    address.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

/-- The write barrier is off, so the opcode fills the new record. -/
theorem fillSig {ptr len cap rec : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (at_ : r 10 = rec) (s88 : readLE m (sp + 88) 8 = len) (s112 : readLE m (sp + 112) 8 = cap)
    (s272 : readLE m (sp + 272) 8 = ptr)
    (write : Span p.writable rec 32) (align : rec.toNat % 8 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4)
    (off : readLE m btcdRV64Barrier 4 = 0)
    (far : DisjointRead rec 32 btcdRV64Barrier 4) (apart : DisjointRead rec 32 sp 648) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 986, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1026 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = ptr ∧ t.regs 10 = rec ∧
        t.mem = puts m rec [(8, 8, len), (16, 8, cap)]) := by
  enter_piece 986 30
  piece_run [s88, s112, at_]
  row_store write align
  piece_run [s88, s112, at_, apart.skip]
  row_store write align
  have addr : site + (12#64 + (8179712 + 698)) = btcdRV64Barrier := by subst eq; rfl
  have zero : readLE (storeLE 8 (storeLE 8 m (rec + 8) len) (rec + 16) cap)
      btcdRV64Barrier 4 = 0 :=
    ((far.storeField 16 8 (by decide)).read_store _ _).trans
      (((far.storeField 8 8 (by decide)).read_store _ _).trans off)
  rw [addr, zero, ite_eq_right (by decide)]
  refine ⟨flag, ?_⟩
  rv_block mapped
  piece_run [s272, at_, apart.skip]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, at_, rfl⟩

/-- The table has room for the next record. -/
theorem fitSig {len cap table : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (write : DataAccess p.writable (r 10) 8) (apart : DisjointRead (r 10) 8 sp 648)
    (s128 : readLE m (sp + 128) 8 = len) (s136 : readLE m (sp + 136) 8 = cap)
    (s288 : readLE m (sp + 288) 8 = table) (room : (len + 1).toNat ≤ cap.toNat) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1026, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1130 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = table ∧ t.regs 6 = cap ∧ t.regs 10 = r 10 ∧ t.regs 11 = len + 1 ∧
        t.mem = storeLE 8 m (r 10) (r 5)) := by
  have skip (off : Word) (fits : off.toNat + 8 ≤ 648) :
      readLE (storeLE 8 m (r 10) (r 5)) (sp + off) 8 = readLE m (sp + off) 8 := by
    have part := apart.field off.toNat 8 fits
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at part
    exact part.read_store m _
  enter_piece 1026 26
  refine putCode mapped ex write fun mapped => ?_
  rv_block mapped
  piece_run [skip, s128, s136]
  rw [ite_eq_right (by simpa using room)]
  rv_block mapped
  piece_run [skip, s288]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The opcode loads the address of the next row. -/
theorem seekSig (seat : Seat p sp vm m) (stack : r 2 = sp)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1130, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 920 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 9 = (r 11 + -1) <<< 3 + r 5 ∧ t.regs 10 = r 10 ∧
        t.regs 11 = r 11 ∧ t.mem = m) := by
  enter_piece 1130 20
  have addr : site + (0#64 + (8179712 + 566)) = btcdRV64Barrier := by subst eq; rfl
  rw [addr, off, ite_eq_left (by decide)]
  subst eq
  exact ⟨flag, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The opcode puts the record into the row and advances. -/
theorem nextSig {idx k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (s224 : readLE m (sp + 224) 8 = k) (s240 : readLE m (sp + 240) 8 = idx)
    (write : DataAccess p.writable (r 9) 8) (apart : DisjointRead (r 9) 8 sp 520) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 920, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 938 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 6 = k ∧ t.regs 8 = idx + 1 ∧ t.regs 9 = r 11 ∧ t.regs 10 = r 5 ∧
        t.regs 12 = r 6 ∧ t.mem = storeLE 8 m (r 9) (r 10)) := by
  have skip (off : Word) (fits : off.toNat + 8 ≤ 520) :
      readLE (storeLE 8 m (r 9) (r 10)) (sp + off) 8 = readLE m (sp + off) 8 := by
    have part := apart.field off.toNat 8 fits
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at part
    exact part.read_store m _
  enter_piece 920 18
  refine putCode mapped ex write fun mapped => ?_
  rv_block mapped 18
  piece_run [skip, s224, s240]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
