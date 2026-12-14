import BtcLean.Impl.ISA.X86.BuildWitnessLayout

/-!
  # x86-64 IsWitnessProgram on an ordinary locking script

  The linked recognizer checks two bytes only when the length lies
  between four and forty-two. It spills its data pointer in the
  first outgoing argument slot of buildWitnessProgram.

  Checked claims:
  * If the witness parser finds no program, IsWitnessProgram returns
    false through the checked RET and writes only the argument slot.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory} {bytes : List UInt8}
  {sp vm data bp g fs : Word} {s t : State} {protect : Word → Prop}
  {respond : State → Option State}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem rangeOfLength {n : Nat} (fits : n < 2 ^ 64) :
    (decide ((word n + -4).toNat < (38 : Word).toNat) || word n + -4 == 38) = true ↔
      4 ≤ n ∧ n ≤ 42 := by
  rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj, ← le_iff_lt_or_eq,
    BitVec.add_neg_eq_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (2^64 - 4 + n) % 2^64 ≤ 38 ↔ _
  omega

private theorem isZero (x : UInt8) :
    ((((x.toBitVec.zeroExtend 64).truncate 8).signExtend 64).truncate 32).zeroExtend 64 == 0 ↔
    x = 0 := by
  obtain ⟨⟨i⟩⟩ := x
  decide +revert +kernel

private theorem rejectedVersion (op : UInt8) :
    let n := (((op.toBitVec.zeroExtend 64 + -81).truncate 32).zeroExtend 64 <<< 56)
    let last := (15 : BitVec 8).zeroExtend 64 <<< 56
    (!(decide (n.toNat < last.toNat) || n == last)) = true ↔
      ¬(81 ≤ op.toNat ∧ op.toNat ≤ 96) := by
  obtain ⟨⟨i⟩⟩ := op
  decide +revert +kernel

/-- A witness program miss returns false with a single pointer
spill and all saved caller fields intact. -/
theorem returns_none (mapped : Mapped btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
    (safe : Apart (sp + 8) btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
    (write : UserSpan p.writable (sp + 8) 8) (stack : r 4 = sp)
    (linkSlot : UserSpan p.readable sp 8) (dest : (readLE m sp 8).toNat < 2 ^ 47)
    (ptr : r 0 = data) (len : r 3 = word bytes.length) (bound : bytes.length < 2 ^ 64)
    (read : UserSpan p.readable data bytes.length) (apart : Apart (sp + 8) data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (absent : Script.witnessProgram? bytes = none) :
    RunToRet (some p) ⟨btcdAMD64IsWitnessProgramBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m sp 8 ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      t.mem = storeLE 8 m (sp + 8) data) := by
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64IsWitnessProgramBase
        btcdAMD64IsWitnessProgram.size) :=
    Need.some.mpr ex
  x86_block mapped
  simp only [zeroAdd, stack, ptr]
  refine ⟨write, ?_⟩
  have framed : Framed m (storeLE 8 m (sp + 8) data) (sp + 8) 8 :=
    fun _ _ away => away.read_store _ _
  have live := framed.mapped safe mapped
  x86_block live
  rw [len]
  simp only [zeroAdd, rangeOfLength bound]
  have link : readLE (storeLE 8 m (sp + 8) data) sp 8 = readLE m sp 8 := by
    apply framed
    have sep : Apart (sp + 8) (sp + 0) 8 := DisjointRead.atOffsets _ (by decide)
    simpa using sep
  by_cases range : 4 ≤ bytes.length ∧ bytes.length ≤ 42
  case neg =>
    rw [ite_eq_right range]
    x86_block live
    x86_block live
    simp only [stack, link]
    exact ⟨linkSlot, dest, trivial, trivial⟩
  rw [ite_eq_left range]
  x86_block live
  simp only [zeroAdd, ptr]
  refine ⟨by simpa using read.field 0 1 (by omega), ?_⟩
  have repr (i : Nat) (h : i < bytes.length) :
      readLE (storeLE 8 m (sp + 8) data) (data + word i) 1 = bytes[i].toBitVec.zeroExtend 64 := by
    rw [BtcLean.Impl.Btcd.RiscV.readByte, framed.byte apart h, contents i h]
  match bytes with
  | [] | [_] => simp at range
  | op :: size :: rest =>
    have first := repr 0 (by simp)
    have second := repr 1 (by simp)
    change readLE _ (data + 0) 1 = op.toBitVec.zeroExtend 64 at first
    change readLE _ (data + 1) 1 = size.toBitVec.zeroExtend 64 at second
    simp only [first, isZero]
    have wrong (valid : op = 0 ∨ 81 ≤ op.toNat ∧ op.toNat ≤ 96) :
        (!(size.toBitVec.zeroExtend 64 == word (op :: size :: rest).length + -2)) = true := by
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro eq
      have bad := congrArg BitVec.toNat eq
      rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.add_neg_eq_sub, BitVec.toNat_sub,
        word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at bad
      change size.toNat = (2^64 - 2 + (op :: size :: rest).length) % 2^64 at bad
      rw [Script.witnessProgram?, ite_eq_left ⟨range.1, range.2, valid, by omega⟩] at absent
      contradiction
    by_cases zero : op = 0
    case' pos =>
      rw [ite_eq_left zero]
      have valid := wrong (.inl zero)
    case' neg =>
      rw [ite_eq_right zero]
      x86_block live
      simp only [rejectedVersion]
      by_cases version : 81 ≤ op.toNat ∧ op.toNat ≤ 96
      case neg =>
        rw [ite_eq_left version]
        x86_block live
        simp only [stack, link]
        exact ⟨linkSlot, dest, trivial, trivial⟩
      rw [ite_eq_right (not_not.mpr version)]
      have valid := wrong (.inr version)
    all_goals
      x86_block live
      simp only [zeroAdd, ptr, len, second]
      refine ⟨read.field 1 1 (by omega), ?_⟩
      rw [ite_eq_left (by assumption)]
      x86_block live
      simp only [stack, link]
      exact ⟨linkSlot, dest, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.BuildWitness
