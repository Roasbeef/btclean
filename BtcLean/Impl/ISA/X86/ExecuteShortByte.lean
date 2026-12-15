import BtcLean.Impl.ISA.X86.ExecuteSmallStart

/-!
  # The x86-64 comparison of one to seven bytes

  Checked claims:
  * When both pointers pass the low-byte test, each checked load
    reads a full eight bytes. Only the measured prefix affects AL.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}

variable {n : Nat} {a b : Word}


private theorem forward (x : Word) (lo : (x <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat) :
    (!(decide ((x <<< 56).toNat < ((248 : Word) <<< 56).toNat) ||
      (x <<< 56 == (248 : Word) <<< 56))) = false := by
  simp only [Bool.not_eq_false', Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    ← BitVec.toNat_inj]
  omega

/-- With the low address bytes at most 248, the checked short
comparison takes the forward eight-byte loads and returns the
test on only the requested bytes. -/
theorem shortByte (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (left : r 6 = a) (right : r 7 = b) (len : r 3 = word n)
    (positive : 0 < n) (short : n < 8)
    (lo : (a <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat)
    (hi : (b <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat)
    (lhs : UserSpan p.readable a 8) (rhs : UserSpan p.readable b 8)
    (link : UserSpan p.readable (r 4) 8) (user : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64MemEqualBodyBase + 274, r, f, m, fs⟩
      (EqualExit m r fs a b n) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size) :=
    Need.some.mpr exec
  have pos : word n ≠ 0 := by interval_cases n <;> decide
  have shift : (-(word n <<< 3)).toNat % 64 = 64 - 8 * n := by
    interval_cases n <;> decide
  x86_block body
  rw [len, ite_eq_right (by simpa using pos)]
  x86_block body
  have lim : (-8 : BitVec 8).zeroExtend 64 = (248 : Word) := rfl
  rw [left, lim, forward a lo, ite_eq_right (by decide)]
  x86_block body
  simp only [left, VectorFrame.zeroAdd, VectorFrame.addZero]
  refine ⟨lhs, ?_⟩
  x86_block body
  rw [right, lim, forward b hi, ite_eq_right (by decide)]
  x86_block body
  simp only [right, VectorFrame.zeroAdd, VectorFrame.addZero]
  refine ⟨rhs, ?_⟩
  x86_block body
  have nz : 64 - 8 * n ≠ 0 := by omega
  simp only [len, shift, ite_eq_right nz, beq_iff_eq, shiftedBytes short]
  refine ⟨trivial, trivial, link, user, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [put_apply, show (0 : Nat) ≠ 4 by decide, ite_true, ite_false, equalLow]
  split
  · exact ⟨iff_of_true rfl (by assumption), Or.inr rfl⟩
  exact ⟨iff_of_false (by decide) (by assumption), Or.inl rfl⟩

end BtcLean.Impl.ISA.X86.Execute
