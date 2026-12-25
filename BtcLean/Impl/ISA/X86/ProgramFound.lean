import BtcLean.Impl.ISA.X86.BuildWitnessCheck

/-!
  # The witness program of a script in btcd on x86-64

  IsWitnessProgram and ExtractWitnessProgramInfo read the version and the
  program of a script without a call.

  Checked claims:
  * If the independent witness parser finds a program, IsWitnessProgram returns
    true.
  * ExtractWitnessProgramInfo then returns the version, the program as a part of
    the script and a nil error.
  * Both functions change only the spill of their first argument.
-/

namespace BtcLean.Impl.ISA.X86.Program

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory} {sp data fs : Word}
  {bytes program : List UInt8} {ver : Nat}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

/-- The comparison of the length accepts 4 to 42 bytes. -/
private theorem bounds {n : Nat} (low : 4 ≤ n) (high : n ≤ 42) :
    (decide ((word n + -4).toNat < (38 : Word).toNat) || word n + -4 == 38) = true := by
  rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, ← le_iff_lt_or_eq,
    BitVec.add_neg_eq_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat]
  change (2^64 - 4 + n % 2^64) % 2^64 ≤ 38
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

private theorem isZero (x : UInt8) :
    ((((x.toBitVec.zeroExtend 64).truncate 8).signExtend 64).truncate 32).zeroExtend 64 == 0 ↔
    x = 0 := by
  obtain ⟨⟨i⟩⟩ := x
  decide +revert +kernel

/-- The comparison of the version byte jumps away on other bytes than OP_1 to
OP_16. -/
private theorem accepted {op : UInt8} (valid : 81 ≤ op.toNat ∧ op.toNat ≤ 96) :
    let n := (((op.toBitVec.zeroExtend 64 + -81).truncate 32).zeroExtend 64 <<< 56)
    let last := (15 : BitVec 8).zeroExtend 64 <<< 56
    ¬(!(decide (n.toNat < last.toNat) || n == last)) = true := by
  obtain ⟨⟨i⟩⟩ := op
  decide +revert +kernel

private theorem length_eq {size : UInt8} {n : Nat} (h : size.toNat + 2 = n) :
    size.toBitVec.zeroExtend 64 = word n + -2 := by
  apply BitVec.eq_of_toNat_eq
  have := size.toNat_lt
  rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.add_neg_eq_sub, BitVec.toNat_sub, word,
    BitVec.toNat_ofNat]
  change size.toNat = (2 ^ 64 - 2 + n % 2 ^ 64) % 2 ^ 64
  omega

/-- IsWitnessProgram returns true on a script with a program. -/
theorem isProgram (mapped : Mapped btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
    (safe : Apart (sp + 8) btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
    (write : UserSpan p.writable (sp + 8) 8) (stack : r 4 = sp)
    (linkSlot : UserSpan p.readable sp 8) (dest : (readLE m sp 8).toNat < 2 ^ 47)
    (ptr : r 0 = data) (len : r 3 = word bytes.length)
    (read : UserSpan p.readable data bytes.length) (apart : Apart (sp + 8) data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (found : Script.witnessProgram? bytes = some (ver, program)) :
    RunToRet (some p) ⟨btcdAMD64IsWitnessProgramBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m sp 8 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 1 ∧
      t.mem = storeLE 8 m (sp + 8) data) := by
  obtain ⟨op, size, rfl, low, high, total, kind⟩ := parts found
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64IsWitnessProgramBase
      btcdAMD64IsWitnessProgram.size) := Need.some.mpr ex
  have framed : Framed m (storeLE 8 m (sp + 8) data) (sp + 8) 8 :=
    fun _ _ away => away.read_store _ _
  have live := framed.mapped safe mapped
  have link : readLE (storeLE 8 m (sp + 8) data) sp 8 = readLE m sp 8 := by
    apply framed
    have sep : Apart (sp + 8) (sp + 0) 8 := DisjointRead.atOffsets _ (by decide)
    simpa using sep
  have repr (i : Nat) (h : i < (op :: size :: program).length) :
      readLE (storeLE 8 m (sp + 8) data) (data + word i) 1 =
        (op :: size :: program)[i].toBitVec.zeroExtend 64 := by
    rw [readByte, framed.byte apart h, contents i h]
  have header : readLE (storeLE 8 m (sp + 8) data) data 1 = op.toBitVec.zeroExtend 64 := by
    have h := repr 0 (by simp)
    rw [show data + word 0 = data from BitVec.add_zero _] at h
    exact h
  have body : readLE (storeLE 8 m (sp + 8) data) (data + 1) 1 = size.toBitVec.zeroExtend 64 :=
    repr 1 (by simp)
  x86_block mapped
  simp only [zeroAdd, stack, ptr]
  refine ⟨write, ?_⟩
  x86_block live
  rw [len]
  simp only [zeroAdd]
  rw [ite_eq_left (bounds low high)]
  x86_block live
  simp only [zeroAdd, ptr]
  refine ⟨by simpa using read.field 0 1 (by omega), ?_⟩
  simp only [addZero, header, isZero]
  have same : (!(size.toBitVec.zeroExtend 64 == word (op :: size :: program).length + -2)) =
      false := by rw [length_eq total, beq_self_eq_true]; rfl
  rcases kind with ⟨zero, -⟩ | ⟨valid, -⟩
  case' inl => rw [ite_eq_left zero]
  case' inr =>
    rw [ite_eq_right (fun h => by rw [h] at valid; exact absurd valid (by decide))]
    x86_block live
    rw [ite_eq_right (accepted valid)]
  all_goals
    x86_block live
    simp only [zeroAdd, ptr, len, body, same]
    refine ⟨read.field 1 1 (by omega), ?_⟩
    rw [ite_eq_right (by decide)]
    x86_block live
    x86_block live
    simp only [stack, link]
    exact ⟨linkSlot, dest, trivial, trivial⟩

/-- The second test of the version byte. -/
private theorem isNonzero (x : UInt8) :
    (!((((x.toBitVec.zeroExtend 64).truncate 8).signExtend 64).truncate 32).zeroExtend 64 == 0) =
      true ↔ x ≠ 0 := by
  obtain ⟨⟨i⟩⟩ := x
  decide +revert +kernel

/-- The version number of OP_1 to OP_16. -/
private theorem number {op : UInt8} (valid : 81 ≤ op.toNat ∧ op.toNat ≤ 96) :
    (((op.toBitVec.zeroExtend 64 + -80).truncate 32).zeroExtend 64 |>.truncate 8).zeroExtend 64 =
      word (op.toNat - 80) := by
  obtain ⟨⟨i⟩⟩ := op
  decide +revert +kernel

/-- ExtractWitnessProgramInfo returns the version and the program. -/
theorem extract
    (mapped : Mapped btcdAMD64ExtractWitnessProgramInfoBase btcdAMD64ExtractWitnessProgramInfo m)
    (ex : UserSpan p.executable btcdAMD64ExtractWitnessProgramInfoBase
      btcdAMD64ExtractWitnessProgramInfo.size)
    (safe : Apart (sp + 8) btcdAMD64ExtractWitnessProgramInfoBase
      btcdAMD64ExtractWitnessProgramInfo.size)
    (write : UserSpan p.writable (sp + 8) 8) (stack : r 4 = sp)
    (linkSlot : UserSpan p.readable sp 8) (dest : (readLE m sp 8).toNat < 2 ^ 47)
    (ptr : r 0 = data) (len : r 3 = word bytes.length)
    (read : UserSpan p.readable data bytes.length) (apart : Apart (sp + 8) data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (found : Script.witnessProgram? bytes = some (ver, program)) :
    RunToRet (some p) ⟨btcdAMD64ExtractWitnessProgramInfoBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m sp 8 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = word ver ∧
      t.regs 3 = data + 2 ∧ t.regs 1 = word program.length ∧ t.regs 7 = r 1 + -2 ∧
      t.regs 6 = 0 ∧ t.regs 8 = 0 ∧ t.mem = storeLE 8 m (sp + 8) data) := by
  obtain ⟨op, size, rfl, low, high, total, kind⟩ := parts found
  have exec : Need (some p) (fun p => UserSpan p.executable btcdAMD64ExtractWitnessProgramInfoBase
      btcdAMD64ExtractWitnessProgramInfo.size) := Need.some.mpr ex
  have framed : Framed m (storeLE 8 m (sp + 8) data) (sp + 8) 8 :=
    fun _ _ away => away.read_store _ _
  have live := framed.mapped safe mapped
  have link : readLE (storeLE 8 m (sp + 8) data) sp 8 = readLE m sp 8 := by
    apply framed
    have sep : Apart (sp + 8) (sp + 0) 8 := DisjointRead.atOffsets _ (by decide)
    simpa using sep
  have repr (i : Nat) (h : i < (op :: size :: program).length) :
      readLE (storeLE 8 m (sp + 8) data) (data + word i) 1 =
        (op :: size :: program)[i].toBitVec.zeroExtend 64 := by
    rw [readByte, framed.byte apart h, contents i h]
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
  x86_block mapped
  simp only [zeroAdd, stack, ptr]
  refine ⟨write, ?_⟩
  x86_block live
  rw [len]
  simp only [zeroAdd]
  rw [ite_eq_left (bounds low high)]
  x86_block live
  simp only [zeroAdd, ptr]
  refine ⟨by simpa using read.field 0 1 (by omega), ?_⟩
  simp only [addZero, header, isZero]
  have same : (!(size.toBitVec.zeroExtend 64 == word (op :: size :: program).length + -2)) =
      false := by rw [length_eq total, beq_self_eq_true]; rfl
  rcases kind with ⟨zero, version⟩ | ⟨valid, version⟩
  · rw [ite_eq_left zero]
    x86_block live
    simp only [zeroAdd, ptr, len, body]
    refine ⟨read.field 1 1 (by omega), ?_⟩
    simp only [same]
    rw [ite_eq_right (by decide)]
    x86_block live
    simp only [isNonzero]
    rw [ite_eq_right (not_not_intro zero)]
    iterate 4 x86_block live
    simp only [zeroAdd, stack, ptr, link]
    exact ⟨linkSlot, dest, trivial, trivial, by rw [version]; rfl, trivial, rest, trivial⟩
  · rw [ite_eq_right (fun h => by rw [h] at valid; exact absurd valid (by decide))]
    x86_block live
    simp only [zeroAdd]
    rw [ite_eq_right (accepted valid)]
    x86_block live
    simp only [zeroAdd, ptr, len, body]
    refine ⟨read.field 1 1 (by omega), ?_⟩
    simp only [same]
    rw [ite_eq_right (by decide)]
    x86_block live
    simp only [isNonzero]
    rw [ite_eq_left (fun h => by rw [h] at valid; exact absurd valid (by decide))]
    iterate 3 x86_block live
    simp only [zeroAdd, stack, ptr, link]
    exact ⟨linkSlot, dest, trivial, trivial, by rw [version]; exact number valid, trivial, rest,
      trivial⟩

end BtcLean.Impl.ISA.X86.Program
