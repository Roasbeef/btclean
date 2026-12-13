import BtcLean.Impl.ISA.Core.ScriptRange
import BtcLean.Script.SigOps.Count

/-!
  # Register arithmetic for Core's signature opcode count

  The two binaries test a pair of adjacent opcodes by subtracting
  the first one and comparing the unsigned result with one. They
  recognize OP_1 through OP_16 by the same test with a bound of 15.

  Checked claims:
  * Each machine's range tests agree with the Script opcode predicates.
  * Both register representations implement addition modulo 2^32.
  * Under the Script byte bound the machine count is exact.
-/

namespace BtcLean.Impl.ISA.Core.Count

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word extend_small)
open BtcLean.Script

/-- RV64 sign-extends the low word after ADDIW and ADDW. -/
abbrev sx (x : Word) : Word := (x.truncate 32).signExtend 64

/-- The x86-64 register file zero-extends a write to a 32-bit register. -/
abbrev zx (x : Word) : Word := (x.truncate 32).zeroExtend 64

/-- JBE takes the branch when either carry or zero is set. -/
abbrev belowEq (x y : Word) : Bool := decide (x.toNat < y.toNat) || (x == y)

/-- The previous opcode encodes a small positive integer. -/
abbrev small (op : UInt8) : Bool := decide (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60)

private theorem less (x y : Word) : decide (x.toNat < y.toNat) = decide (x < y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

private theorem le (x y : Word) : decide (x.toNat ≤ y.toNat) = decide (x ≤ y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

private theorem ranges (x : BitVec 8) :
    let w := x.zeroExtend 64
    (decide ((sx (w + -172)).toNat ≤ (1 : Word).toNat) = ((x == 172) || (x == 173))) ∧
    (decide ((sx (w + -174)).toNat ≤ (1 : Word).toNat) = ((x == 174) || (x == 175))) ∧
    (decide ((15 : Word).toNat < (sx (w + -81)).toNat) = !(decide (81 ≤ x ∧ x ≤ 96))) ∧
    (belowEq (zx (zx (w + -172))) (zx 1) = ((x == 172) || (x == 173))) ∧
    (belowEq (zx (zx (w + -174))) (zx 1) = ((x == 174) || (x == 175))) ∧
    (belowEq (zx (zx (w + -81))) (zx 15) = decide (81 ≤ x ∧ x ≤ 96)) := by
  simp only [sx, zx, belowEq, less, le]
  bv_decide

/-- All six range tests identify the same opcode classes as the Lean counter. -/
theorem classify (op : UInt8) :
    (decide ((sx (word op.toNat + -172)).toNat ≤ (1 : Word).toNat) = isCheckSigOpcode op) ∧
    (decide ((sx (word op.toNat + -174)).toNat ≤ (1 : Word).toNat) = isCheckMultiSigOpcode op) ∧
    (decide ((15 : Word).toNat < (sx (word op.toNat + -81)).toNat) = !small op) ∧
    (belowEq (zx (zx (word op.toNat + -172))) (zx 1) = isCheckSigOpcode op) ∧
    (belowEq (zx (zx (word op.toNat + -174))) (zx 1) = isCheckMultiSigOpcode op) ∧
    (belowEq (zx (zx (word op.toNat + -81))) (zx 15) = small op) := by
  have byte : word op.toNat = op.toBitVec.zeroExtend 64 := by
    change BitVec.ofNat 64 op.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]
  rw [byte]
  have h := ranges op.toBitVec
  have eq (b : UInt8) : (op.toBitVec == b.toBitVec) = (op == b) := by
    apply Bool.eq_iff_iff.mpr
    simp [UInt8.toBitVec_inj]
  have n : decide (81 ≤ op.toBitVec ∧ op.toBitVec ≤ 96) = small op := by
    simp [small, BitVec.le_def]
  erw [eq 172, eq 173, eq 174, eq 175, n] at h
  exact h

private theorem addLow (x y : Word) :
    sx (sx x + y) = sx (x + y) ∧ zx (zx x + y) = zx (x + y) ∧
    zx (zx x) = zx x := by
  unfold sx zx
  bv_decide

/-- ADDIW increments the signed representation of the low word. -/
theorem addS (n k : Nat) : sx (sx (word n) + word k) = sx (word (n + k)) := by
  rw [(addLow _ _).1, word, word, word, BitVec.ofNat_add]

/-- A 32-bit ADD increments the unsigned representation of the low word. -/
theorem addZ (n k : Nat) : zx (zx (word n) + word k) = zx (word (n + k)) := by
  rw [(addLow _ _).2.1, word, word, word, BitVec.ofNat_add]

/-- Reloading a zero-extended low word leaves it unchanged. -/
theorem again (x : Word) : zx (zx x) = zx x := (addLow x 0).2.2

private theorem scaled (a b : Word) :
    sx (sx (a + -80) + sx b) = sx (b + (a - 80)) ∧
    zx (a + (zx b + -80)) = zx (b + (a - 80)) := by
  unfold sx zx
  bv_decide

/-- The two accurate MULTISIG paths both add the decoded previous opcode. -/
theorem precise (prev : UInt8) (acc : Nat) (ok : small prev = true) :
    sx (sx (word prev.toNat + -80) + sx (word acc)) = sx (word (acc + (prev.toNat - 80))) ∧
    zx (word prev.toNat + (zx (word acc) + -80)) = zx (word (acc + (prev.toNat - 80))) := by
  have h := scaled (word prev.toNat) (word acc)
  simp only [small, decide_eq_true_eq] at ok
  erw [Tokenizer.word_sub (n := prev.toNat) (i := 80) (by omega)] at h
  simpa only [word, BitVec.ofNat_add] using h

/-- A count bounded by the worst-case contribution per byte fits in both
representations whenever the script is short enough for that bound. -/
theorem exactCount (accurate : Bool) (bytes : List UInt8) (fits : 20 * bytes.length < 2 ^ 31) :
    sx (word (sigOpCount accurate bytes)) = word (sigOpCount accurate bytes) ∧
    zx (word (sigOpCount accurate bytes)) = word (sigOpCount accurate bytes) := by
  have bound := lt_of_le_of_lt (sigOpCount_le_length accurate bytes) fits
  refine ⟨extend_small bound, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [zx, BitVec.toNat_setWidth_of_le (by decide)]
  simp [BitVec.truncate, word]
  omega

end BtcLean.Impl.ISA.Core.Count
