import BtcLean.Impl.ISA.RV64.P2SHEntry

/-!
  # Routing a represented script to the RV64 P2SH checks

  Even a length with the external bias must fit in the four-byte
  field. The signed load preserves all 32 bits used by the comparisons.

  Checked claims:
  * A length other than 23 always selects the false exit.
  * A candidate at length 23 reaches the test for its own storage mode.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.P2SH

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

private theorem extend_injective {i j : Nat} (left : i < 2 ^ 32) (right : j < 2 ^ 32)
    (same : ((word i).truncate 32).signExtend 64 = ((word j).truncate 32).signExtend 64) :
    i = j := by
  have h := congrArg BitVec.toInt same
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_inj, ← BitVec.toNat_inj, BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, word, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat] at h
  omega

/-- Any other script length reaches the early mismatch branch in
either prevector layout across the represented length range. -/
theorem mismatch {n : Nat} (layout : Storage m (r 10) data n)
    (fit : n < 2 ^ 31) (other : n ≠ 23) :
    route base (((readLE m (r 10 + 28) 4).truncate 32).signExtend 64) = base + 32 := by
  have skip {k : Nat} (bound : k < 2 ^ 32) (a : k ≠ 23) (b : k ≠ 52) :
      route base (((word k).truncate 32).signExtend 64) = base + 32 := by
    have no23 : ((word k).truncate 32).signExtend 64 ≠ 23 :=
      fun eq => a (extend_injective bound (by decide : 23 < 2 ^ 32) eq)
    have no52 : ((word k).truncate 32).signExtend 64 ≠ 52 :=
      fun eq => b (extend_injective bound (by decide : 52 < 2 ^ 32) eq)
    rw [route, ite_eq_right no23, ite_eq_right no52]
  rcases layout with ⟨raw, size, _⟩ | ⟨raw, _⟩ <;> rw [raw] <;> apply skip <;> omega

/-- A 23-byte script reaches the inline or external test with
its original data pointer still available after the two spills. -/
theorem candidate (layout : Storage m (r 10) data 23) (frame : Framed m heap sp 32)
    (apart : DisjointRead sp 32 (r 10) 32) (access : DataAccess p.readable (r 10) 8)
    (arg : regs 10 = r 10) :
    let pc := route base (((readLE m (r 10 + 28) 4).truncate 32).signExtend 64)
    (pc = base + 98 ∧ regs 10 = data) ∨
      (pc = base + 58 ∧ readLE heap (regs 10) 8 = data ∧ DataAccess p.readable (regs 10) 8) := by
  dsimp only
  rw [arg]
  rcases layout with ⟨raw, _, ptr⟩ | ⟨raw, ptr⟩ <;> rw [raw]
  · exact .inl ⟨rfl, ptr⟩
  · exact .inr ⟨rfl, (frame _ _ (by simpa using apart.field 0 8 (by decide))).trans ptr, access⟩

end BtcLean.Impl.ISA.RV64.Verify.P2SH
