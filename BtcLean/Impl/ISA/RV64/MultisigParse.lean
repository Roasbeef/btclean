import BtcLean.Impl.ISA.RV64.MultisigKept

/-!
  # The parser calls of the RV64 OP_CHECKMULTISIG opcode

  The walk checks the encoding of a new signature and parses it. Two flags in
  the record keep the result for the next keys.

  Checked claims:
  * Each straight run of these instructions ends at the stated address, with
    the stated registers and memory.
  * After a refused signature the walk is at its head with the same registers.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word}
variable {src len cap keys sigs n k i left more j : Word}

/-- The walk asks for the encoding of a new signature. STRICTENC is off. -/
theorem askEncoding {word0 rec : Word} (seat : Seat p sp vm m) (stack : r 2 = sp) (self : r 10 = vm)
    (at_ : r 19 = rec) (flags : readLE m vm 4 = word0) (off : word0 &&& 2048 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1690, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckSignatureEncodingBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 1856 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = r 24 ∧
        t.regs 12 = r 21 ∧ t.regs 13 = r 28 ∧ t.mem = puts m sp [(296, 8, rec)]) := by
  have word := slot_first 4 seat.engine seat.lined (by decide) (by decide)
  enter_piece 1690 166
  piece_run [self, at_, word, seat.apart.skip_base, flags, off]
  rw [show BitVec.signExtend 64 (BitVec.truncate 32 2048#64) = (2048 : Word) by decide, off,
    ite_eq_left (by decide)]
  rv_block mapped
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, self, rfl, rfl, rfl, rfl⟩

/-- The signature is not a DER signature, so the opcode fails. -/
theorem refuseEncoding (seat : Seat p sp vm m) (bad : r 10 ≠ 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1856, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 2404 ∧ t.regs = r ∧ t.mem = m) := by
  enter_piece 1856 4
  rw [ite_eq_left (by simpa using bad)]
  subst eq
  exact ⟨_, .refl, rfl, rfl, rfl⟩

/-- The opcode returns the error of the encoding check. -/
theorem leaveEncoding {back : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (link : readLE m sp 8 = back) (even : back &&& ~~~1 = back) :
    RunToRet (some p) ⟨btcdRV64OpCheckMultiSigBase + 2404, r, m⟩ (fun t =>
      t.pc = back ∧ t.regs 2 = sp + 600 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.regs 11 = r 11 ∧ t.mem = m) := by
  have mapped := seat.image
  have ex : Need (some p) (fun p => TextAccess p btcdRV64OpCheckMultiSigBase
      btcdRV64OpCheckMultiSig.size) := Need.some.mpr seat.run
  rv_block mapped
  rw [stack, link]
  exact ⟨slot_first 8 seat.read seat.align (by decide) (by decide), even, rfl, trivial⟩

/-- The encoding is good, so the walk parses the signature. -/
theorem askSignature {ptr size scap : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (good : r 10 = 0) (s320 : readLE m (sp + 320) 8 = ptr) (s152 : readLE m (sp + 152) 8 = size)
    (s176 : readLE m (sp + 176) 8 = scap) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1856, r, m⟩ (fun t =>
      t.pc = btcdRV64ECDSASignatureParsesBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 1870 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧ t.regs 11 = size ∧ t.regs 12 = scap ∧
        t.mem = m) := by
  enter_piece 1856 14
  rw [ite_eq_right (by simpa using good)]
  rv_block mapped
  piece_run [s320, s152, s176]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- A byte store writes the low byte of the register. -/
private theorem store_low {a : Word} : storeLE 1 m a (r 10) = storeLE 1 m a (r 10 &&& 0xff) := by
  funext x
  refine ite_congr rfl (fun first => ?_) fun _ => rfl
  rw [Nat.lt_one_iff.mp first]
  generalize r 10 = v
  bv_decide

/-- The signature does not parse. The walk notes this and goes to the next key. -/
theorem badSignature {rec : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (kept : Kept sp vm src len cap keys sigs n k i left more j m)
    (at_ : readLE m (sp + 296) 8 = rec) (span : Span p.writable rec 32) (align : rec.toNat % 8 = 0)
    (far : DisjointRead rec 32 sp 648) (bad : r 10 &&& 0xff = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1870, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1568 ∧ t.regs 27 = r 27 ∧
        Walking sp vm src len cap keys sigs n k i left more t.regs ∧ t.regs 20 = j ∧
        t.mem = storeLE 1 (storeLE 1 m (rec + 24) 0) (rec + 25) 1) := by
  enter_piece 1870 52
  piece_run [at_]
  row_store span align
  row_store span align
  rw [store_low, bad] at mapped ⊢
  rw [ite_eq_right (by simp)]
  rv_block mapped
  piece_run [far.skip, far.skip_base, kept.count, kept.index, kept.length, kept.room, kept.total,
    kept.used, kept.left,
    kept.more, kept.sigs, kept.source, kept.keys, kept.engine]
  subst eq
  exact ⟨_, .refl, rfl, rfl, ⟨stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩

/-- The signature parses. The walk notes this and asks for the encoding of the key. -/
theorem goodSignature {rec kptr klen kcap : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (self : readLE m (sp + 640) 8 = vm) (s336 : readLE m (sp + 336) 8 = kptr)
    (s208 : readLE m (sp + 208) 8 = klen) (s216 : readLE m (sp + 216) 8 = kcap)
    (at_ : readLE m (sp + 296) 8 = rec) (span : Span p.writable rec 32) (align : rec.toNat % 8 = 0)
    (far : DisjointRead rec 32 sp 648) (good : r 10 &&& 0xff = 1) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1870, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckPubKeyEncodingBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 1940 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = kptr ∧ t.regs 12 = klen ∧
        t.regs 13 = kcap ∧ t.mem = storeLE 1 (storeLE 1 m (rec + 24) 1) (rec + 25) 1) := by
  enter_piece 1870 70
  piece_run [at_]
  row_store span align
  row_store span align
  rw [store_low, good] at mapped ⊢
  rw [ite_eq_left (by simp)]
  rv_block mapped
  piece_run [far.skip, far.skip_base, self, s336, s208, s216]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The signature was good before, so the walk asks for the encoding of the key. -/
theorem goodBefore {rec : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (at_ : r 19 = rec) (span : Span p.readable rec 32) (align : rec.toNat % 8 = 0)
    (r24 : readLE m (rec + 24) 1 = 1) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1678, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckPubKeyEncodingBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 1940 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 22 ∧
        t.regs 12 = r 23 ∧ t.regs 13 = r 13 ∧ t.mem = m) := by
  have a24 : DataAccess p.readable (rec + 24) 1 :=
    Spend.rvSlot span align (by decide) (by decide) (by decide)
  enter_piece 1678 262
  piece_run [at_, a24, r24]
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
