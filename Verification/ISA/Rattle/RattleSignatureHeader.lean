import RattleSegment
import BtcLean.Impl.ISA.SignatureImages

/-!
  # Linked btcd signature header checks

  The DER body excludes the signature hash type. The size checks
  precede any memory read. The second byte is read only when the
  sequence tag matches.

  Checked claims:
  * The linked x86-64 checker tests the sequence tag, compares the
    encoded length with the slice length minus two and selects the
    corresponding error or continuation PC.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 850000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem different (x y : Word) : (!(x == y)) = true ↔ x ≠ y := by simp

private theorem shifted (x y : Byte) :
    (x.zeroExtend 64 <<< 56) = (y.zeroExtend 64 <<< 56) ↔ x = y := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := x)]
  simp [BitVec.zeroExtend, Nat.shiftLeft_eq]
  omega

/-- The checker rejects an incorrect tag after two cycles. Otherwise
five more cycles select the encoded-length error or the next check. -/
theorem signature_header
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (tag : UserSpan p.readable (r 3) 1)
    (length : m (r 3) = 0x30 → UserSpan p.readable (r 3 + 1) 1) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 74, r, f, m, fs⟩ (fun k t =>
      let b := (m (r 3 + 1)).zeroExtend 64
      k = (if m (r 3) = 0x30 then 7 else 2) ∧
      t.pc = btcdAMD64CheckSignatureEncodingBase +
        (if m (r 3) ≠ 0x30 then 1121 else if b ≠ r 1 - 2 then 1058 else 105) ∧
      t.regs = (if m (r 3) = 0x30 then put (put r 6 b) 8 (r 1 - 2) else r) ∧
      t.fsBase = fs ∧ t.mem = m) := by
  rattle_block mapped
  simp only [zeroAdd, addZero, readByte, different, Ne, shifted]
  refine ⟨tag, ?_⟩
  by_cases hit : m (r 3) = 0x30
  · simp only [ite_eq_right (not_not.mpr hit), ite_eq_left hit]
    rattle_block mapped
    simp only [zeroAdd, readByte, different, Ne, BitVec.sub_eq_add_neg]
    refine ⟨length hit, ?_⟩
    split <;> exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp only [ite_eq_left hit, ite_eq_right hit]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl⟩

#assert_axioms signature_header

end BtcLean.Impl.ISA.X86.Rattle
