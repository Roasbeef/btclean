import BtcLean.Impl.ISA.X86.ExecuteSmallWord

/-!
  # The checked x86-64 scalar comparison loop

  Checked claims:
  * A differing word gives an immediate zero return.
  * Matching eight-byte reads advance both pointers, and the final
    word covers the remainder. Only the selected spans are read.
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


variable {i k : Nat}

private theorem extendEight
    (before : ∀ j : Nat, j < i → m (a + word j) = m (b + word j))
    (same : readLE m (a + word i) 8 = readLE m (b + word i) 8) :
    ∀ j : Nat, j < i + 8 → m (a + word j) = m (b + word j) := by
  intro j hj
  by_cases prior : j < i
  · exact before j prior
  have eq := (equalWordAt m a b i).mp same (j - i) (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at eq

/-- Entering the loop after i matching bytes, the return reports
whether the full original input ranges agree. -/
theorem smallLoop (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (left : r 6 = a + word i) (right : r 7 = b + word i) (len : r 3 = word k)
    (lhs : UserSpan p.readable a n) (rhs : UserSpan p.readable b n)
    (link : UserSpan p.readable (r 4) 8) (user : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (full : 8 ≤ n) (part : i + k = n)
    (before : ∀ j : Nat, j < i → m (a + word j) = m (b + word j))
    (size : n < 64) :
    RunToRet (some p) ⟨btcdAMD64MemEqualBodyBase + 224, r, f, m, fs⟩
      (EqualExit m r fs a b n) := by
  induction k using Nat.strong_induction_on generalizing i r f with
  | h k ih =>
    by_cases last : k ≤ 8
    · exact smallWord body exec left right len lhs rhs link user full part before last
    have more : (decide ((word k).toNat < (8 : Word).toNat) || word k == (8 : Word)) =
        false := by
      have large : (8 : Word).toNat < (word k).toNat := by
        simp only [word, BitVec.toNat_ofNat, show (8 : Word).toNat = 8 from rfl]
        omega
      have ne : word k ≠ 8 := ne_of_apply_ne BitVec.toNat large.ne'
      rw [decide_eq_false large.not_gt, beq_eq_false_iff_ne.mpr ne]
      rfl
    have access : Need (some p)
        (fun p => UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size) :=
      Need.some.mpr exec
    x86_block body
    rw [len, more, ite_eq_right (by decide)]
    x86_block body
    simp only [left, right, VectorFrame.zeroAdd, VectorFrame.addZero, beq_iff_eq]
    refine ⟨lhs.field i 8 (by omega), rhs.field i 8 (by omega), ?_⟩
    split
    · rename_i same
      have step : word (i + 8) = word i + 8 := by
        rw [word, BitVec.ofNat_add]
        rfl
      refine ih (k - 8) (by omega) (i := i + 8) ?_ ?_ ?_ ?_ ?_ (by omega)
        (extendEight before same)
      · rw [step, ← BitVec.add_assoc]
        rfl
      · rw [step, ← BitVec.add_assoc]
        rfl
      · change r 3 - 8 = word (k - 8)
        have eq : word k = word (k - 8) + 8 := by
          rw [word, ← Nat.sub_add_cancel (by omega : 8 ≤ k), BitVec.ofNat_add,
            Nat.add_sub_cancel]
          rfl
        rw [len, eq, BitVec.add_sub_cancel]
      · exact link
      exact user
    rename_i bad
    x86_block body
    have no : ¬∀ j : Nat, j < n → m (a + word j) = m (b + word j) := by
      intro all
      exact bad ((equalWordAt _ _ _ _).mpr fun j hj => all _ (by omega))
    exact ⟨link, user, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      iff_of_false (show (0 : BitVec 8) ≠ 1 by decide) no,
      Or.inl rfl⟩

end BtcLean.Impl.ISA.X86.Execute
