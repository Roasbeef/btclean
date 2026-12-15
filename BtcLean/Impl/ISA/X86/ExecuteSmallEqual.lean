import BtcLean.Impl.ISA.X86.ExecuteSmallLoop

/-!
  # The linked x86-64 comparison for short signatures

  Checked claims:
  * For one through 63 bytes the checked return reports exactly
    bytewise equality. Comparisons below eight bytes require two
    full readable words and both forward-load address tests.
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


/-- On distinct buffers the checked scalar path returns AL equal
to one exactly when all n pairs of bytes match. For a short tail
at entry the caller supplies the extra read permissions and
establishes that both pointers select forward loads. -/
theorem smallMemEqual (mapped : Mapped btcdAMD64MemEqualBase btcdAMD64MemEqual m)
    (ex : UserSpan p.executable btcdAMD64MemEqualBase btcdAMD64MemEqual.size)
    (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (distinct : a ≠ b) (left : r 0 = a) (right : r 3 = b) (len : r 1 = word n)
    (positive : 0 < n) (size : n < 64)
    (forward : n < 8 → (a <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat ∧
      (b <<< 56).toNat ≤ ((248 : Word) <<< 56).toNat)
    (lhs : UserSpan p.readable a (max 8 n)) (rhs : UserSpan p.readable b (max 8 n))
    (link : UserSpan p.readable (r 4) 8) (user : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    Returns p ⟨btcdAMD64MemEqualBase, r, f, m, fs⟩ (EqualExit m r fs a b n) := by
  obtain ⟨_, v, path, pc, top, bp, g, tls, lo, hi, heap, x, y, width⟩ :=
    smallStart (fs := fs) (f := f) mapped ex body exec distinct left right len size
  have run : RunToRet (some p) v (EqualExit m v.regs v.fsBase a b n) := by
    rw [← heap] at body user ⊢
    rw [← top] at link user
    by_cases short : n < 8
    · rw [max_eq_left short.le] at lhs rhs
      have ret := shortByte (f := v.flags) (fs := v.fsBase) body exec x y width
        positive short (forward short).1 (forward short).2 lhs rhs link user
      rw [ite_eq_left short] at pc
      rw [← pc] at ret
      exact ret
    have full := Nat.le_of_not_lt short
    rw [max_eq_right full] at lhs rhs
    have ret := smallLoop (f := v.flags) (fs := v.fsBase) (i := 0) body exec
      (by simpa [word] using x) (by simpa [word] using y) width lhs rhs link user
      full (by omega) (by simp) size
    rw [ite_eq_right short] at pc
    rw [← pc] at ret
    exact ret
  obtain ⟨before, t, last, decoded, step, ret⟩ := run
  refine ⟨before, t, path.trans last, decoded, step, ?_⟩
  unfold EqualExit at *
  rw [top, bp, g, tls, lo, hi] at ret
  exact ret

end BtcLean.Impl.ISA.X86.Execute
