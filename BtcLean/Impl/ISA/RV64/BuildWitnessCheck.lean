import BtcLean.Impl.ISA.RV64.EngineFields
import BtcLean.Impl.ISA.WitnessImages
import BtcLean.Script.Spend.WitnessProgram

/-!
  # A failed witness program test in btcd on RV64

  The linked IsWitnessProgram checks the length before reading
  either header byte. Its sole store spills the argument pointer
  in the caller's outgoing argument area.

  Checked claims:
  * The length test selects exactly four through forty-two bytes.
  * If the independent witness parser finds no program, the linked
    function returns false and changes only its pointer spill.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp vm data ra : Word}
  {bytes : List UInt8}

private theorem bounds {n : Nat} (fits : n < 2 ^ 64) :
    (word n + -4).toNat ≤ (38 : Word).toNat ↔ 4 ≤ n ∧ n ≤ 42 := by
  rw [BitVec.add_neg_eq_sub, BitVec.toNat_sub, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change (2^64 - 4 + n) % 2^64 ≤ 38 ↔ _
  omega

private theorem version (x : UInt8) :
    (15 : Word).toNat < (x.toBitVec.zeroExtend 64 + -81 &&& 255).toNat ↔
      ¬(81 ≤ x.toNat ∧ x.toNat ≤ 96) := by
  have test (v : BitVec 8) :
      (15 : Word) < (v.zeroExtend 64 + -81 &&& 255) ↔ ¬(81 ≤ v ∧ v ≤ 96) := by
    bv_decide
  rw [← BitVec.lt_def, test, BitVec.le_def, BitVec.le_def]
  rfl

private theorem sizeMismatch {op size : UInt8} {rest : List UInt8}
    (valid : op = 0 ∨ 81 ≤ op.toNat ∧ op.toNat ≤ 96)
    (range : 4 ≤ (op :: size :: rest).length ∧ (op :: size :: rest).length ≤ 42)
    (miss : Script.witnessProgram? (op :: size :: rest) = none) :
    size.toBitVec.zeroExtend 64 ≠ word (op :: size :: rest).length + -2 := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth_of_le (by decide), BitVec.add_neg_eq_sub, BitVec.toNat_sub, word,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (op :: size :: rest).length < 2^64)] at h
  change size.toNat = (2^64 - 2 + (op :: size :: rest).length) % 2^64 at h
  rw [Script.witnessProgram?, ite_eq_left ⟨range.1, range.2, valid, by omega⟩] at miss
  contradiction

/-- When the independent witness parser finds no program, the linked
IsWitnessProgram retires its return with a false result. Its only write
is the eight-byte pointer spill above the return slot. -/
theorem returns_none (mapped : Mapped btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram m)
    (ex : TextAccess p btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size)
    (safe : DisjointRead (sp + 8) 8 btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size)
    (write : DataAccess p.writable (sp + 8) 8)
    (stack : r 2 = sp) (even : r 1 &&& ~~~1 = r 1)
    (ptr : r 10 = data) (len : r 11 = word bytes.length) (bound : bytes.length < 2 ^ 64)
    (read : Span p.readable data bytes.length) (apart : DisjointRead (sp + 8) 8 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (absent : Script.witnessProgram? bytes = none) :
    RunToRet (some p) ⟨btcdRV64IsWitnessProgramBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
      t.mem = storeLE 8 m (sp + 8) data) := by
  have ex₁ : Need (some p)
      (fun p => TextAccess p btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [stack, ptr]
  refine ⟨write, ?_⟩
  have frame : Framed m (storeLE 8 m (sp + 8) data) (sp + 8) 8 :=
    fun _ _ away => away.read_store _ _
  have live := frame.mapped safe mapped
  rv_block live
  rw [len]
  by_cases range : 4 ≤ bytes.length ∧ bytes.length ≤ 42
  case neg =>
    rw [ite_eq_right (by rw [decide_eq_true_eq, bounds bound]; exact range)]
    rv_block live
    rv_block live
    exact ⟨even, stack, trivial⟩
  rw [ite_eq_left (by rw [decide_eq_true_eq, bounds bound]; exact range)]
  have first : DataAccess p.readable data 1 :=
    ⟨Nat.mod_one _, by simpa using read.field 0 1 (by omega)⟩
  have second : DataAccess p.readable (data + 1) 1 :=
    ⟨Nat.mod_one _, read.field 1 1 (by omega)⟩
  have repr (i : Nat) (h : i < bytes.length) :
      readLE (storeLE 8 m (sp + 8) data) (data + word i) 1 = bytes[i].toBitVec.zeroExtend 64 := by
    rw [readByte, frame.byte apart h, contents i h]
  match bytes with
  | [] | [_] => simp at range
  | op :: size :: rest =>
    have header : readLE (storeLE 8 m (sp + 8) data) data 1 = op.toBitVec.zeroExtend 64 := by
      have h := repr 0 (by simp)
      rw [show data + word 0 = data from BitVec.add_zero _] at h
      exact h
    have body : readLE (storeLE 8 m (sp + 8) data) (data + 1) 1 =
        size.toBitVec.zeroExtend 64 := repr 1 (by simp)
    rv_block live
    rw [ptr]
    refine ⟨first, ?_⟩
    rw [header]
    by_cases zero : op = 0
    · rw [ite_eq_left (by rw [zero]; decide)]
      rv_block live
      rw [ptr, len]
      refine ⟨second, ?_⟩
      rw [body, ite_eq_left (by rw [bne_iff_ne]; exact sizeMismatch (.inl zero) range absent)]
      rv_block live
      exact ⟨even, stack, trivial⟩
    have nz : op.toBitVec.zeroExtend 64 ≠ 0 := by
      rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth_of_le (by decide)]
      exact fun h => zero (UInt8.toNat_inj.mp h)
    rw [ite_eq_right (fun h => nz (beq_iff_eq.mp h))]
    rv_block live
    by_cases valid : 81 ≤ op.toNat ∧ op.toNat ≤ 96
    case neg =>
      rw [ite_eq_left (by rw [decide_eq_true_eq, version]; exact valid)]
      rv_block live
      exact ⟨even, stack, trivial⟩
    rw [ite_eq_right (by rw [decide_eq_true_eq, version]; exact not_not_intro valid)]
    rv_block live
    rw [ptr, len]
    refine ⟨second, ?_⟩
    rw [body, ite_eq_left (by rw [bne_iff_ne]; exact sizeMismatch (.inr valid) range absent)]
    rv_block live
    exact ⟨even, stack, trivial⟩

end BtcLean.Impl.ISA.RV64.BuildWitness
