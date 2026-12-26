import BtcLean.Impl.ISA.RV64.MultisigSeat

/-!
  # The script code of the RV64 OP_CHECKMULTISIG opcode

  The opcode takes the current script after the last executed OP_CODESEPARATOR.
  From a legacy script it removes every signature. In a version-zero witness
  program it goes on with this script code.

  Checked claims:
  * Each straight run of these instructions ends at the stated address, with
    the stated registers and memory.
  * The three words of the script code are those of a Go slice expression.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}

/-- The script code of the opcode: the current script after the last executed
OP_CODESEPARATOR. -/
theorem loadScript {scripts idx count text size cap sep : Word} (seat : Seat p sp vm m)
    (stack : r 2 = sp) (engine : r 10 = vm)
    (e136 : readLE m (vm + 136) 8 = count) (e152 : readLE m (vm + 152) 8 = idx)
    (e128 : readLE m (vm + 128) 8 = scripts) (e168 : readLE m (vm + 168) 8 = sep)
    (inside : idx.toNat < count.toNat) {row : Word}
    (at_ : scripts + 24 * idx = row) (span : Span p.readable row 24) (align : row.toNat % 8 = 0)
    (t0 : readLE m row 8 = text) (t8 : readLE m (row + 8) 8 = size)
    (t16 : readLE m (row + 16) 8 = cap) (part : sep.toNat ≤ size.toNat) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1278, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1344 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = text + (sep &&& (sep - cap).sshiftRight 63) ∧ t.regs 6 = size - sep ∧
        t.regs 8 = cap - sep ∧ t.regs 10 = vm ∧ t.regs 7 = 24 ∧ t.mem = m) := by
  have shift (c : Word) : scripts + (24 * idx + c) = row + c := by rw [← at_, BitVec.add_assoc]
  enter_piece 1278 70
  piece_run [engine, e136, e152]
  refine ⟨Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide),
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using inside)]
  rv_block mapped
  piece_run [engine, e128, e168, at_, shift, t8]
  refine ⟨Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide),
    Spend.rvSlot span align (by decide) (by decide) (by decide),
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using part)]
  rv_block mapped 66
  piece_run [engine, at_, shift, t0, t16]
  subst eq
  exact ⟨Spend.rvSlot span align (by decide) (by decide) (by decide),
    slot_first 8 span align (by decide) (by decide),
    _, .refl, rfl, stack, rfl, rfl, rfl, rfl, engine, rfl, rfl⟩

/-- In a legacy script the opcode goes on with the first signature. -/
theorem startRemoval {tab : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (engine : r 10 = vm)
    (s288 : readLE m (sp + 288) 8 = tab) (e392 : readLE m (vm + 392) 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1344, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1418 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧ t.regs 9 = tab ∧ t.regs 10 = vm ∧
        t.regs 11 = 0 ∧ t.regs 7 = r 7 ∧ t.regs 16 = tab ∧ t.mem = m) := by
  enter_piece 1344 34
  piece_run [engine, e392]
  refine ⟨Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  piece_run [s288]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, engine, rfl, rfl, rfl, rfl⟩

/-- In a version-zero witness program the opcode goes on with the walk. -/
theorem skipRemoval {tab k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (engine : r 10 = vm)
    (s288 : readLE m (sp + 288) 8 = tab) (s128 : readLE m (sp + 128) 8 = k)
    (e392 : readLE m (vm + 392) 8 ≠ 0) (e384 : readLE m (vm + 384) 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1344, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1544 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧
        t.regs 10 = vm ∧ t.regs 12 = k ∧ t.regs 16 = tab ∧ t.mem = m) := by
  enter_piece 1344 34
  piece_run [engine]
  refine ⟨Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using e392)]
  rv_block mapped
  piece_run [engine, e384]
  refine ⟨Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  piece_run [s288, s128]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, engine, rfl, rfl, rfl⟩

/-- The opcode calls removeSignature for the next signature. -/
theorem askRemoval {i k rec sig len cap : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (idx : r 11 = i) (s128 : readLE m (sp + 128) 8 = k) (more : i.toInt < k.toInt)
    (slot : DataAccess p.readable (r 9) 8) (at_ : readLE m (r 9) 8 = rec)
    (apart : DisjointRead sp 520 (r 9) 8) (span : Span p.readable rec 24)
    (align : rec.toNat % 8 = 0) (far : DisjointRead sp 648 rec 24) (t0 : readLE m rec 8 = sig)
    (t8 : readLE m (rec + 8) 8 = len) (t16 : readLE m (rec + 16) 8 = cap) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1418, r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveSignatureBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 1454 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 5 ∧ t.regs 11 = r 6 ∧ t.regs 12 = r 8 ∧
        t.regs 13 = sig ∧ t.regs 14 = len ∧ t.regs 15 = cap ∧
        t.mem = puts m sp [(256, 8, i), (344, 8, r 9)]) := by
  enter_piece 1418 36
  piece_run [idx, s128]
  rw [ite_eq_right (by simpa using more)]
  rv_block mapped
  piece_run [idx, apart.skip_base, at_, far.skip, far.skip_base, t0, t8, t16]
  subst eq
  exact ⟨slot, slot_first 8 span align (by decide) (by decide),
    Spend.rvSlot span align (by decide) (by decide) (by decide),
    Spend.rvSlot span align (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CONST_SCRIPTCODE is off, so the opcode goes on with the shorter script. -/
theorem nextRemoval {word0 : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (self : readLE m (sp + 640) 8 = vm) (flags : readLE m vm 4 = word0)
    (off : word0 &&& 0x100000 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1454, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1392 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  enter_piece 1454 20
  piece_run [self]
  refine ⟨slot_first 4 seat.engine seat.lined (by decide) (by decide), ?_⟩
  rw [flags, off, ite_eq_left (by decide)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- The opcode advances to the next signature. -/
theorem stepRemoval {i slot tab : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (self : readLE m (sp + 640) 8 = vm) (s344 : readLE m (sp + 344) 8 = slot)
    (s256 : readLE m (sp + 256) 8 = i) (s288 : readLE m (sp + 288) 8 = tab) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1392, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1418 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = r 10 ∧ t.regs 6 = r 11 ∧ t.regs 8 = r 12 ∧ t.regs 9 = slot + 8 ∧
        t.regs 10 = vm ∧ t.regs 11 = i + 1 ∧ t.regs 7 = 24 ∧
        t.regs 16 = tab ∧ t.mem = m) := by
  refine region_enter (isa_region btcdRV64OpCheckMultiSig 1392 30).property seat.image
    seat.run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped 26
  piece_run [self, s344, s256, s288]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All signatures are removed. -/
theorem endRemoval {i k : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (idx : r 11 = i) (s128 : readLE m (sp + 128) 8 = k) (last : k.toInt ≤ i.toInt) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1418, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1544 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧
        t.regs 10 = r 10 ∧ t.regs 12 = k ∧ t.regs 16 = r 16 ∧ t.mem = m) := by
  enter_piece 1418 8
  piece_run [idx, s128]
  rw [ite_eq_left (by simpa using last)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The opcode saves the script code and prepares the walk. -/
theorem startWalk {n keys sigs total : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (s232 : readLE m (sp + 232) 8 = n) (s328 : readLE m (sp + 328) 8 = keys)
    (s184 : readLE m (sp + 184) 8 = total) (s224 : readLE m (sp + 224) 8 = sigs) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1544, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1570 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧ t.regs 9 = n + 1 ∧
        t.regs 10 = r 10 ∧ t.regs 11 = 0 ∧ t.regs 12 = r 12 ∧ t.regs 13 = -1 ∧
        t.regs 15 = keys ∧ t.regs 16 = r 16 ∧ t.regs 17 = total ∧ t.regs 18 = sigs ∧
        t.mem = puts m sp [(160, 8, r 6), (168, 8, r 8), (312, 8, r 5)]) := by
  enter_piece 1544 24
  piece_run [s232, s328, s184, s224]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
