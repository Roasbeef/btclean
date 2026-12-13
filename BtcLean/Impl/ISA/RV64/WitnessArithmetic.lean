import BtcLean.Impl.ISA.RV64.WitnessEntry

/-!
  # RV64 witness size and version comparisons

  The external case combines a subtraction of the storage bias and
  the minimum length. The byte comparison narrows the version offset
  before the unsigned branch.

  Checked claims:
  * The external size test accepts exactly 4 through 42 bytes.
  * The nonzero version test accepts exactly OP_1 through OP_16.
  * The direct push test compares the size byte plus two with the length.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

open BtcLean.Impl.ISA.Core.Count (sx)

private theorem bounds (x : Word) (h : x < 0x80000000) :
    sx (sx (x + 29) + -33) ≤ 38 ↔ 4 ≤ x ∧ x ≤ 42 := by
  unfold sx
  bv_decide

/-- For every represented script, the external range test accepts
exactly the lengths from four through forty-two. -/
theorem externalSize {n : Nat} (fit : n < 2 ^ 31) :
    (sx (sx (word (n + 29)) + -33)).toNat ≤ (38 : Word).toNat ↔ 4 ≤ n ∧ n ≤ 42 := by
  have w : (word n).toNat = n := by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have small : word n < 0x80000000 := by
    rw [BitVec.lt_def, w]
    exact fit
  rw [show word (n + 29) = word n + 29 from BitVec.ofNat_add .., ← BitVec.le_def,
    bounds _ small, BitVec.le_def, BitVec.le_def, w]
  rfl

private theorem versions (x : BitVec 8) :
    (15 : Word) < (sx (x.zeroExtend 64 + -81) &&& 255) ↔ ¬(81 ≤ x ∧ x ≤ 96) := by
  unfold sx
  bv_decide

/-- The unsigned byte comparison branches away on all opcodes
outside the positive version range. -/
theorem version (op : UInt8) :
    (15 : Word).toNat < (sx (word op.toNat + -81) &&& 255).toNat ↔
      ¬(81 ≤ op.toNat ∧ op.toNat ≤ 96) := by
  have eq : word op.toNat = op.toBitVec.zeroExtend 64 := by
    change BitVec.ofNat 64 op.toBitVec.toNat = _
    rw [BitVec.ofNat_toNat]
  rw [eq, ← BitVec.lt_def, versions, BitVec.le_def, BitVec.le_def]
  rfl

/-- Shifting the length and adding two to the size byte retain their
exact values throughout the witness candidate range. -/
theorem direct {n : Nat} (bound : n ≤ 42) (size : UInt8) :
    ((word n <<< 32) >>> 32) = sx (word size.toNat + 2) ↔ size.toNat + 2 = n := by
  have clear (x : Word) : ((x <<< 32) >>> 32) = Core.Count.zx x := by
    unfold Core.Count.zx
    bv_decide
  have := size.toNat_lt
  rw [clear, Core.Count.zeroWord (by omega), show word size.toNat + 2 = word (size.toNat + 2)
    from (BitVec.ofNat_add ..).symm, sx, Tokenizer.extend_small (by omega), ← BitVec.toNat_inj,
    word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.RV64.Verify.Witness
