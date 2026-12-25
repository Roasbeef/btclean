import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.RV64.MultisigKept
import BtcLean.Impl.ISA.SegwitImages

/-!
  # The signature check of the RV64 OP_CHECKMULTISIG opcode

  For a good signature and a good key the walk computes the signature hash of
  its script version and calls the ECDSA check. A true verdict moves on to the next
  signature. The walk moves on to the next key in every case.

  Checked claims:
  * Each straight run of these instructions ends at the stated address, with
    the stated registers and memory.
  * Every way back to the head of the walk leaves the same registers, up to
    the two counters.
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

/-- The encoding of the key is accepted, so the walk parses the key. -/
theorem askKeyParse {kptr klen kcap : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (good : r 10 = 0) (s336 : readLE m (sp + 336) 8 = kptr)
    (s208 : readLE m (sp + 208) 8 = klen) (s216 : readLE m (sp + 216) 8 = kcap) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1940, r, m⟩ (fun t =>
      t.pc = btcdRV64ECDSAPubKeyParsesBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 1954 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = kptr ∧ t.regs 11 = klen ∧
        t.regs 12 = kcap ∧ t.mem = m) := by
  enter_piece 1940 14
  rw [ite_eq_right (by simpa using good)]
  rv_block mapped
  piece_run [s336, s208, s216]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- The key does not parse, so the walk goes to the next key. -/
theorem badKey (seat : Seat p sp vm m) (stack : r 2 = sp)
    (kept : Kept sp vm src len cap keys sigs n k i left more j m) (bad : r 10 &&& 0xff = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1954, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1568 ∧ t.regs 27 = r 27 ∧
        Walking sp vm src len cap keys sigs n k i left more t.regs ∧ t.regs 20 = j ∧
        t.mem = m) := by
  enter_piece 1954 40
  rw [ite_eq_right (by simpa using bad)]
  rv_block mapped
  piece_run [kept.count, kept.index, kept.length, kept.room, kept.total, kept.used, kept.left,
    kept.more, kept.sigs, kept.source, kept.keys, kept.engine]
  subst eq
  exact ⟨_, .refl, rfl, rfl, ⟨stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩

/-- The key parses, so the walk asks for the signature hash. -/
theorem askDigest {idx hash : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (kept : Kept sp vm src len cap keys sigs n k i left more j m) (good : r 10 &&& 0xff = 1)
    (version : readLE m (vm + 392) 8 = 0) (e72 : readLE m (vm + 72) 8 = idx)
    (s84 : readLE m (sp + 84) 4 = hash) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1954, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 2110 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = src ∧ t.regs 11 = len ∧ t.regs 12 = cap ∧
        t.regs 13 = hash ∧ t.regs 14 = vm + 8 ∧ t.regs 15 = idx ∧ t.mem = m) := by
  have a392 : DataAccess p.readable (vm + 392) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  have a72 : DataAccess p.readable (vm + 72) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  enter_piece 1954 156
  rw [ite_eq_left (by simp [show r 10 &&& 255#64 = 1#64 from good])]
  rv_block mapped
  piece_run [kept.engine, a392, version]
  rw [ite_eq_left (by decide)]
  rv_block mapped
  piece_run [a72, e72, s84, kept.source, kept.length, kept.room]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- In a version-zero witness program the walk asks for the BIP143 hash. -/
theorem askWitness {idx hash hashes amount : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (kept : Kept sp vm src len cap keys sigs n k i left more j m) (good : r 10 &&& 0xff = 1)
    (program : readLE m (vm + 392) 8 ≠ 0) (version : readLE m (vm + 384) 8 = 0)
    (e96 : readLE m (vm + 96) 8 = hashes) (present : hashes ≠ 0)
    (e72 : readLE m (vm + 72) 8 = idx) (e416 : readLE m (vm + 416) 8 = amount)
    (s84 : readLE m (sp + 84) 4 = hash) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 1954, r, m⟩ (fun t =>
      t.pc = btcdRV64WitnessSignatureHashBase ∧
        t.regs 1 = btcdRV64OpCheckMultiSigBase + 2080 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        (t.regs 10 = src ∧ t.regs 11 = len ∧ t.regs 12 = cap ∧ t.regs 13 = hashes ∧
          t.regs 14 = hash ∧ t.regs 15 = vm + 8 ∧ t.regs 16 = idx ∧ t.regs 17 = amount) ∧
        t.mem = m) := by
  have a392 : DataAccess p.readable (vm + 392) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  have a384 : DataAccess p.readable (vm + 384) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  have a96 : DataAccess p.readable (vm + 96) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  have a72 : DataAccess p.readable (vm + 72) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  have a416 : DataAccess p.readable (vm + 416) 8 :=
    Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide)
  enter_piece 1954 156
  rw [ite_eq_left (by simp [show r 10 &&& 255#64 = 1#64 from good])]
  rv_block mapped
  piece_run [kept.engine, a392]
  rw [ite_eq_right (by simpa using program)]
  rv_block mapped
  piece_run [kept.engine, a384, version]
  rw [ite_eq_right (by decide)]
  rv_block mapped
  piece_run [a96, e96]
  rw [ite_eq_left (by simpa using present)]
  rv_block mapped
  piece_run [a72, e72, a416, e416, s84, kept.source, kept.length, kept.room]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The BIP143 hash comes without an error. -/
theorem passWitness (seat : Seat p sp vm m) (stack : r 2 = sp) (nil : r 13 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2080, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 2110 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  enter_piece 2080 30
  rw [ite_eq_left (by simpa using nil)]
  subst eq
  exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
-- One block holds the 22 stores of the record.
/-- The opcode builds the record of the base verifier and calls it. -/
theorem fillRecord {kp kl kc sq sl sc : Word} (seat : Seat p sp vm m) (stack : r 2 = sp)
    (s208 : readLE m (sp + 208) 8 = kl) (s216 : readLE m (sp + 216) 8 = kc)
    (s336 : readLE m (sp + 336) 8 = kp) (s152 : readLE m (sp + 152) 8 = sl)
    (s176 : readLE m (sp + 176) 8 = sc) (s320 : readLE m (sp + 320) 8 = sq)
    (s640 : readLE m (sp + 640) 8 = vm) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2110, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckSignatureBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 2218 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = readLE m (vm + 88) 8 ∧
        t.regs 11 = sp + 416 ∧
       t.mem = puts m sp [(416, 8, 0), (424, 8, 0), (432, 8, 0), (440, 8, 0), (448, 8, 0), (456, 8,
         0),
         (464, 8, 0), (472, 8, 0), (480, 8, 0), (488, 8, 0), (496, 8, 0), (504, 8, 0), (512, 8, 0),
         (432, 8, kl), (440, 8, kc), (424, 8, kp), (456, 8, sl), (464, 8, sc), (448, 8, sq),
         (480, 8, sl), (488, 8, sc), (472, 8, sq), (504, 8, r 11), (512, 8, r 12), (496, 8,
         r 10)]) := by
  enter_piece 2110 108
  piece_run [s208, s216, s336, s152, s176, s320, s640]
  refine ⟨Spend.rvSlot seat.engine seat.lined (by decide) (by decide) (by decide), ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl⟩

/-- The key signed the digest. One signature is matched. -/
theorem matched (seat : Seat p sp vm m) (stack : r 2 = sp)
    (kept : Kept sp vm src len cap keys sigs n k i left more j m) (good : r 10 &&& 0xff = 1) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2218, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1568 ∧ t.regs 27 = r 27 ∧
        Walking sp vm src len cap keys sigs n k (i + 1) (left + -1) more t.regs ∧ t.regs 20 = j ∧
        t.mem = m) := by
  enter_piece 2218 56
  rw [ite_eq_right (by simp [show r 10 &&& 255#64 = 1#64 from good])]
  rv_block mapped
  piece_run [kept.count, kept.index, kept.length, kept.room, kept.total, kept.used, kept.left,
    kept.more, kept.sigs, kept.source, kept.keys, kept.engine]
  rv_block mapped
  piece_run [kept.count, kept.index, kept.length, kept.room, kept.total, kept.used, kept.left,
    kept.more, kept.sigs, kept.source, kept.keys, kept.engine]
  subst eq
  exact ⟨_, .refl, rfl, rfl, ⟨stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩

/-- The key did not sign the digest. -/
theorem unmatched (seat : Seat p sp vm m) (stack : r 2 = sp)
    (kept : Kept sp vm src len cap keys sigs n k i left more j m) (bad : r 10 &&& 0xff = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2218, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1568 ∧ t.regs 27 = r 27 ∧
        Walking sp vm src len cap keys sigs n k i left more t.regs ∧ t.regs 20 = j ∧
        t.mem = m) := by
  enter_piece 2218 56
  rw [ite_eq_left (by simpa using bad)]
  rv_block mapped
  piece_run [kept.count, kept.index, kept.length, kept.room, kept.total, kept.used, kept.left,
    kept.more, kept.sigs, kept.source, kept.keys, kept.engine]
  subst eq
  exact ⟨_, .refl, rfl, rfl, ⟨stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩

/-- An empty signature matches no key. The walk still asks for the encoding of the key. -/
theorem emptySignature (seat : Seat p sp vm m) (stack : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2274, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckPubKeyEncodingBase ∧ t.regs 1 = btcdRV64OpCheckMultiSigBase + 2282 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 22 ∧
        t.regs 12 = r 23 ∧ t.regs 13 = r 13 ∧ t.mem = m) := by
  enter_piece 2274 8
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After the check the walk goes to the next key. -/
theorem afterEmpty (seat : Seat p sp vm m) (stack : r 2 = sp)
    (kept : Kept sp vm src len cap keys sigs n k i left more j m) (good : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64OpCheckMultiSigBase + 2282, r, m⟩ (fun t =>
      t.pc = btcdRV64OpCheckMultiSigBase + 1568 ∧ t.regs 27 = r 27 ∧
        Walking sp vm src len cap keys sigs n k i left more t.regs ∧ t.regs 20 = j ∧
        t.mem = m) := by
  enter_piece 2282 36
  rw [ite_eq_right (by simpa using good)]
  rv_block mapped
  piece_run [kept.count, kept.index, kept.length, kept.room, kept.total, kept.used, kept.left,
    kept.more, kept.sigs, kept.source, kept.keys, kept.engine]
  subst eq
  exact ⟨_, .refl, rfl, rfl, ⟨stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Multisig
