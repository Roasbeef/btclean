import BtcLean.Impl.ISA.RV64.ExecuteParseError

/-!
  # The script slice of an RV64 base verifier

  After the parser returns, btcd takes the script that the engine runs and
  drops the bytes up to the last executed OP_CODESEPARATOR. The engine holds
  its scripts as an array of slices. The array, the current script and the
  separator are arbitrary here.

  Checked claims:
  * The three bounds checks pass, and the registers hold the shortened slice.
  * Any error of the parser takes the branch that returns an empty record.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm len cap : Word}
  {table count index sep ptr size room : Word}

set_option maxHeartbeats 850000 in
-- The three range tests read the engine, one slice record and the arguments.
/-- With a nil error, the engine's current script loses its first bytes. Go
keeps the pointer of a slice whose capacity shrinks to zero. -/
theorem selectSlice
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (top : r 2 = sp) (read : Span p.readable sp 240) (aligned : sp.toNat % 8 = 0)
    (nil : r 11 = 0)
    (engine : readLE m (sp + 232) 8 = vm) (length : readLE m (sp + 216) 8 = len)
    (capacity : readLE m (sp + 224) 8 = cap) (fits : (len + -1).toNat ≤ cap.toNat)
    (fields : Span p.readable (vm + 128) 48) (base : vm.toNat % 8 = 0)
    (scripts : readLE m (vm + 128) 8 = table) (used : readLE m (vm + 136) 8 = count)
    (current : readLE m (vm + 152) 8 = index) (last : readLE m (vm + 168) 8 = sep)
    (inside : index.toNat < count.toNat)
    (record : Span p.readable (table + index * 24) 24)
    (lined : (table + index * 24).toNat % 8 = 0)
    (first : readLE m (table + index * 24) 8 = ptr)
    (second : readLE m (table + (index * 24 + 8)) 8 = size)
    (third : readLE m (table + (index * 24 + 16)) 8 = room)
    (cut : sep.toNat ≤ size.toNat) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase + 134, r, m⟩
      (fun u => u.mem = m ∧ u.pc = btcdRV64ParseBaseSigVerifierBase + 220 ∧ u.regs 2 = sp ∧
        u.regs 27 = r 27 ∧ u.regs 5 = vm ∧
        u.regs 6 = ptr + (sep &&& (sep - room).sshiftRight 63) ∧ u.regs 7 = size - sep ∧
        u.regs 24 = room - sep ∧ u.regs 12 = len ∧ u.regs 25 = len + -1 ∧ u.regs 8 = cap ∧
        u.regs 10 = r 10) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, engine, used, current]
  have field (off : Nat) (fit : off + 8 ≤ 48) (even : off % 8 = 0) :
      DataAccess p.readable (vm + (128 + BitVec.ofNat 64 off)) 8 := by
    rw [← BitVec.add_assoc]
    refine ⟨?_, fields.field off 8 fit⟩
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [BitVec.reduceToNat]
    omega
  have entry (off : Nat) (fit : off + 8 ≤ 24) (even : off % 8 = 0) :
      DataAccess p.readable (table + (index * 24 + BitVec.ofNat 64 off)) 8 := by
    rw [← BitVec.add_assoc]
    refine ⟨?_, record.field off 8 fit⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have start := entry 0 (by decide) (by decide)
  rw [show index * 24 + BitVec.ofNat 64 0 = index * 24 from BitVec.add_zero _] at start
  rw [ite_eq_right (by simpa only [decide_eq_true_eq, not_lt, not_le] using inside)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), field 8 (by decide)
    (by decide), field 24 (by decide) (by decide), ?_⟩
  rv_block mapped
  simp only [scripts, last, second]
  rw [ite_eq_right (by simpa only [decide_eq_true_eq, not_lt, not_le] using cut)]
  refine ⟨field 0 (by decide) (by decide), entry 8 (by decide) (by decide),
    field 40 (by decide) (by decide), ?_⟩
  rv_block mapped
  simp only [top, first, third, length, capacity]
  rw [ite_eq_right (by simpa only [decide_eq_true_eq, not_lt, not_le] using fits)]
  exact ⟨entry 16 (by decide) (by decide), start,
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A non-nil error skips the script. -/
theorem selectFailed
    (mapped : Mapped btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier m)
    (ex : TextAccess p btcdRV64ParseBaseSigVerifierBase btcdRV64ParseBaseSigVerifier.size)
    (failed : r 11 ≠ 0) :
    CheckedArrives p ⟨btcdRV64ParseBaseSigVerifierBase + 134, r, m⟩ (fun t =>
      t.pc = btcdRV64ParseBaseSigVerifierBase + 356 ∧ t.regs = r ∧ t.mem = m) := by
  rv_block mapped
  rw [ite_eq_left (by simpa using failed)]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

private theorem negative_shift {x y : Word} (lt : x < y) (small : y < 0x8000000000000000#64) :
    (x - y).sshiftRight 63 = BitVec.allOnes 64 := by
  bv_decide

/-- The pointer moves by the dropped length unless the capacity is used up. -/
theorem slice_start (cut : sep.toNat ≤ room.toNat) (small : room.toNat < 2 ^ 63) :
    ptr + (sep &&& (sep - room).sshiftRight 63) = if sep = room then ptr else ptr + sep := by
  by_cases eq : sep = room
  · rw [ite_eq_left eq, eq, BitVec.sub_self, BitVec.zero_sshiftRight, BitVec.and_zero,
      BitVec.add_zero]
  rw [ite_eq_right eq, negative_shift, BitVec.and_allOnes]
  · exact BitVec.lt_def.mpr (lt_of_le_of_ne cut fun h => eq (BitVec.eq_of_toNat_eq h))
  exact BitVec.lt_def.mpr small

end BtcLean.Impl.ISA.RV64.Execute
