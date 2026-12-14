import BtcLean.Impl.ISA.RV64.EvalSeparatorStore

/-!
  # The stack check following OP_CODESEPARATOR

  The direct handler joins the limit check halfway through, after
  computing the main stack depth and loading both alternate pointers.

  Checked claims:
  * Every pair of represented stack depths reaches the correct
    successor according to the combined 1000-item limit.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base b : Word}
  {n k : Nat}

/-- At the separator join, the branch goes to the stack error
precisely when the two stacks have more than 1000 elements in total. -/
theorem separatorLimit (mapped : Text.Mapped base limitCode m)
    (depth : r 12 = word n) (factor : r 20 = 0xaaaaaaaaaaaaaaab)
    (alt : r 26 = b) (last : r 25 = b + word (24 * k))
    (mainFits : 24 * n < 2 ^ 63) (altFits : 24 * k < 2 ^ 63)
    (ex : TextAccess p base limitCode.size) :
    CheckedArrives p ⟨base + 24, r, m⟩ (fun t =>
      t.pc = (if 1000 < n + k then base + 5148 else base + 48) ∧ Tested r m t) := by
  rv_block mapped
  simp only [depth, alt, last, factor, count b altFits, word, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, show (1000 : Word).toNat = 1000 by rfl,
    Nat.mod_eq_of_lt (show k + n < 2 ^ 64 by omega), decide_eq_true_eq]
  by_cases many : 1000 < n + k
  case' pos =>
    rw [ite_eq_right (by omega), ite_eq_left many]
    rv_block mapped
  case' neg => rw [ite_eq_left (by omega), ite_eq_right many]
  all_goals
    refine ⟨_, .refl, rfl, rfl, ?_⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨_, j14, j15, _, _, _⟩ := hj
    simp [put_apply, j14, j15]

end BtcLean.Impl.ISA.RV64.Eval
