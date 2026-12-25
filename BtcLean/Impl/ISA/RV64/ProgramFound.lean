import BtcLean.Impl.ISA.RV64.BuildWitnessCheck

/-!
  # The witness program of a script in btcd on RV64

  IsWitnessProgram and ExtractWitnessProgramInfo read the version and the
  program of a script without a call.

  Checked claims:
  * If the independent witness parser finds a program, IsWitnessProgram returns
    true.
  * ExtractWitnessProgramInfo then returns the version, the program as a part of
    the script and a nil error.
  * Both functions change only the spill of their first argument.
-/

namespace BtcLean.Impl.ISA.RV64.Program

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp data : Word}
  {bytes program : List UInt8} {ver : Nat}

private theorem bounds {n : Nat} (fits : n < 2 ^ 64) :
    (word n + -4).toNat ≤ (38 : Word).toNat ↔ 4 ≤ n ∧ n ≤ 42 := by
  rw [BitVec.add_neg_eq_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (2^64 - 4 + n) % 2^64 ≤ 38 ↔ _
  omega

private theorem numbered (x : UInt8) :
    (15 : Word).toNat < (x.toBitVec.zeroExtend 64 + -81 &&& 255).toNat ↔
      ¬(81 ≤ x.toNat ∧ x.toNat ≤ 96) := by
  have test (v : BitVec 8) :
      (15 : Word) < (v.zeroExtend 64 + -81 &&& 255) ↔ ¬(81 ≤ v ∧ v ≤ 96) := by
    bv_decide
  rw [← BitVec.lt_def, test, BitVec.le_def, BitVec.le_def]
  rfl

private theorem number (x : UInt8) (valid : 81 ≤ x.toNat ∧ x.toNat ≤ 96) :
    x.toBitVec.zeroExtend 64 + -80 &&& 255 = word (x.toNat - 80) := by
  apply BitVec.eq_of_toNat_eq
  have test (v : BitVec 8) (low : 81 ≤ v) (high : v ≤ 96) :
      (v.zeroExtend 64 + -80 &&& 255) = v.zeroExtend 64 - 80 := by
    bv_decide
  rw [test x.toBitVec valid.1 valid.2, BitVec.toNat_sub, BitVec.toNat_setWidth_of_le (by decide),
    word, BitVec.toNat_ofNat]
  change (2 ^ 64 - 80 + x.toNat) % 2 ^ 64 = _
  omega

/-- What the parser found. -/
private theorem parts (found : Script.witnessProgram? bytes = some (ver, program)) :
    ∃ op size, bytes = op :: size :: program ∧ 4 ≤ bytes.length ∧ bytes.length ≤ 42 ∧
      size.toNat + 2 = bytes.length ∧
      (op = 0 ∧ ver = 0 ∨ (81 ≤ op.toNat ∧ op.toNat ≤ 96) ∧ ver = op.toNat - 80) := by
  match bytes with
  | [] | [_] => simp [Script.witnessProgram?] at found
  | op :: size :: rest =>
    rw [Script.witnessProgram?] at found
    split at found
    case isFalse => contradiction
    case isTrue range =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
      refine ⟨op, size, rfl, range.1, range.2.1, range.2.2.2, ?_⟩
      by_cases zero : op = 0
      · exact .inl ⟨zero, ite_eq_left zero⟩
      · exact .inr ⟨range.2.2.1.resolve_left zero, ite_eq_right zero⟩

/-- A script with a witness program has 4 to 42 bytes. -/
theorem size (found : Script.witnessProgram? bytes = some (ver, program)) :
    4 ≤ bytes.length ∧ bytes.length ≤ 42 := by
  obtain ⟨_, _, _, low, high, _⟩ := parts found
  exact ⟨low, high⟩

private theorem length_eq {size : UInt8} {n : Nat} (h : size.toNat + 2 = n) :
    size.toBitVec.zeroExtend 64 = word n + -2 := by
  apply BitVec.eq_of_toNat_eq
  have := size.toNat_lt
  rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.add_neg_eq_sub, BitVec.toNat_sub, word,
    BitVec.toNat_ofNat]
  change size.toNat = (2 ^ 64 - 2 + n % 2 ^ 64) % 2 ^ 64
  omega

/-- IsWitnessProgram returns true on a script with a program. -/
theorem isProgram (mapped : Mapped btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram m)
    (ex : TextAccess p btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size)
    (safe : DisjointRead (sp + 8) 8 btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size)
    (write : DataAccess p.writable (sp + 8) 8)
    (stack : r 2 = sp) (even : r 1 &&& ~~~1 = r 1)
    (ptr : r 10 = data) (len : r 11 = word bytes.length)
    (read : Span p.readable data bytes.length) (apart : DisjointRead (sp + 8) 8 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (found : Script.witnessProgram? bytes = some (ver, program)) :
    RunToRet (some p) ⟨btcdRV64IsWitnessProgramBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      t.mem = storeLE 8 m (sp + 8) data) := by
  obtain ⟨op, size, rfl, low, high, total, kind⟩ := parts found
  have frame : Framed m (storeLE 8 m (sp + 8) data) (sp + 8) 8 :=
    fun _ _ away => away.read_store _ _
  have live := frame.mapped safe mapped
  have first : DataAccess p.readable data 1 :=
    ⟨Nat.mod_one _, by simpa using read.field 0 1 (by omega)⟩
  have second : DataAccess p.readable (data + 1) 1 :=
    ⟨Nat.mod_one _, read.field 1 1 (by omega)⟩
  have repr (i : Nat) (h : i < (op :: size :: program).length) :
      readLE (storeLE 8 m (sp + 8) data) (data + word i) 1 =
        (op :: size :: program)[i].toBitVec.zeroExtend 64 := by
    rw [readByte, frame.byte apart h, contents i h]
  have header : readLE (storeLE 8 m (sp + 8) data) data 1 = op.toBitVec.zeroExtend 64 := by
    have h := repr 0 (by simp)
    rw [show data + word 0 = data from BitVec.add_zero _] at h
    exact h
  have body : readLE (storeLE 8 m (sp + 8) data) (data + 1) 1 = size.toBitVec.zeroExtend 64 :=
    repr 1 (by simp)
  have ex₁ : Need (some p) (fun p => TextAccess p btcdRV64IsWitnessProgramBase
      btcdRV64IsWitnessProgram.size) := Need.some.mpr ex
  rv_block mapped
  rw [stack, ptr]
  refine ⟨write, ?_⟩
  rv_block live
  rw [len, ite_eq_left (by rw [decide_eq_true_eq, bounds (by omega)]; exact ⟨low, high⟩)]
  rv_block live
  rw [ptr]
  refine ⟨first, ?_⟩
  rw [header]
  rcases kind with ⟨zero, -⟩ | ⟨valid, -⟩
  · rw [ite_eq_left (by rw [zero]; decide)]
    rv_block live
    rw [ptr, len]
    refine ⟨second, ?_⟩
    rw [body, ite_eq_right (by rw [bne_iff_ne, length_eq total]; exact not_not_intro rfl)]
    rv_block live
    rv_block live
    exact ⟨even, stack, trivial⟩
  have nz : op.toBitVec.zeroExtend 64 ≠ 0 := by
    rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide)]
    intro h
    change op.toNat = 0 at h
    omega
  rw [ite_eq_right (fun h => nz (beq_iff_eq.mp h))]
  rv_block live
  rw [ite_eq_right (by rw [decide_eq_true_eq, numbered]; exact not_not_intro valid)]
  rv_block live
  rw [ptr, len]
  refine ⟨second, ?_⟩
  rw [body, ite_eq_right (by rw [bne_iff_ne, length_eq total]; exact not_not_intro rfl)]
  rv_block live
  rv_block live
  exact ⟨even, stack, trivial⟩

/-- ExtractWitnessProgramInfo returns the version and the program. -/
theorem extract
    (mapped : Mapped btcdRV64ExtractWitnessProgramInfoBase btcdRV64ExtractWitnessProgramInfo m)
    (ex : TextAccess p btcdRV64ExtractWitnessProgramInfoBase
      btcdRV64ExtractWitnessProgramInfo.size)
    (safe : DisjointRead (sp + 8) 8 btcdRV64ExtractWitnessProgramInfoBase
      btcdRV64ExtractWitnessProgramInfo.size)
    (write : DataAccess p.writable (sp + 8) 8)
    (stack : r 2 = sp) (even : r 1 &&& ~~~1 = r 1)
    (ptr : r 10 = data) (len : r 11 = word bytes.length)
    (read : Span p.readable data bytes.length) (apart : DisjointRead (sp + 8) 8 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (found : Script.witnessProgram? bytes = some (ver, program)) :
    RunToRet (some p) ⟨btcdRV64ExtractWitnessProgramInfoBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = word ver ∧
      t.regs 11 = data + 2 ∧ t.regs 12 = word program.length ∧ t.regs 13 = r 12 + -2 ∧
      t.regs 14 = 0 ∧ t.regs 15 = 0 ∧ t.mem = storeLE 8 m (sp + 8) data) := by
  obtain ⟨op, size, rfl, low, high, total, kind⟩ := parts found
  have frame : Framed m (storeLE 8 m (sp + 8) data) (sp + 8) 8 :=
    fun _ _ away => away.read_store _ _
  have live := frame.mapped safe mapped
  have first : DataAccess p.readable data 1 :=
    ⟨Nat.mod_one _, by simpa using read.field 0 1 (by omega)⟩
  have second : DataAccess p.readable (data + 1) 1 :=
    ⟨Nat.mod_one _, read.field 1 1 (by omega)⟩
  have repr (i : Nat) (h : i < (op :: size :: program).length) :
      readLE (storeLE 8 m (sp + 8) data) (data + word i) 1 =
        (op :: size :: program)[i].toBitVec.zeroExtend 64 := by
    rw [readByte, frame.byte apart h, contents i h]
  have header : readLE (storeLE 8 m (sp + 8) data) data 1 = op.toBitVec.zeroExtend 64 := by
    have h := repr 0 (by simp)
    rw [show data + word 0 = data from BitVec.add_zero _] at h
    exact h
  have body : readLE (storeLE 8 m (sp + 8) data) (data + 1) 1 = size.toBitVec.zeroExtend 64 :=
    repr 1 (by simp)
  have rest : word (op :: size :: program).length + -2 = word program.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [List.length_cons] at high ⊢
    rw [BitVec.add_neg_eq_sub, BitVec.toNat_sub, word, word, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    change (2 ^ 64 - 2 + _) % 2 ^ 64 = _
    omega
  have ex₁ : Need (some p) (fun p => TextAccess p btcdRV64ExtractWitnessProgramInfoBase
      btcdRV64ExtractWitnessProgramInfo.size) := Need.some.mpr ex
  rv_block mapped
  rw [stack, ptr]
  refine ⟨write, ?_⟩
  rv_block live
  rw [len, ite_eq_left (by rw [decide_eq_true_eq, bounds (by omega)]; exact ⟨low, high⟩)]
  rv_block live
  rw [ptr]
  refine ⟨first, ?_⟩
  rw [header]
  rcases kind with ⟨zero, version⟩ | ⟨valid, version⟩
  · rw [ite_eq_left (by rw [zero]; decide)]
    rv_block live
    rw [ptr, len]
    refine ⟨second, ?_⟩
    rw [body, ite_eq_right (by rw [bne_iff_ne, length_eq total]; exact not_not_intro rfl)]
    rv_block live
    rw [ite_eq_right (by rw [zero]; decide)]
    iterate 4 rv_block live
    exact ⟨even, stack, trivial, by rw [version]; rfl, by rw [ptr], rest, trivial⟩
  have nz : op.toBitVec.zeroExtend 64 ≠ 0 := by
    rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide)]
    intro h
    change op.toNat = 0 at h
    omega
  rw [ite_eq_right (fun h => nz (beq_iff_eq.mp h))]
  rv_block live
  rw [ite_eq_right (by rw [decide_eq_true_eq, numbered]; exact not_not_intro valid)]
  rv_block live
  rw [ptr, len]
  refine ⟨second, ?_⟩
  rw [body, ite_eq_right (by rw [bne_iff_ne, length_eq total]; exact not_not_intro rfl)]
  rv_block live
  rw [ite_eq_left (bne_iff_ne.mpr nz)]
  iterate 3 rv_block live
  exact ⟨even, stack, trivial, by rw [version, number op valid], by rw [ptr], rest, trivial⟩

end BtcLean.Impl.ISA.RV64.Program
