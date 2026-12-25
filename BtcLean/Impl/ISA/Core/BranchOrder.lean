import BtcLean.Impl.ISA.Core.Memcmp
import BtcLean.Script.Taproot.Hash

/-!
  # The order of the two children of a TapBranch

  Core hashes the smaller child first and compares the two with memcmp. For
  equal children both orders give the same message.

  Checked claims:
  * The sign of the result selects the order that BIP341 requires.
-/

namespace BtcLean.Impl.ISA.Core.Memcmp

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Script.Taproot (bytesLe tapBranchHash tapBranchHash_comm)
open BtcLean.Secp256k1 (taggedHash)

variable {a b : List UInt8} {ret : Word}

/-- A smaller list is at most the other one. -/
theorem le_of_lt : ∀ {a b : List UInt8}, compare a b = .lt → bytesLe a b = true
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    rw [List.compare_cons_cons] at h
    rw [bytesLe]
    by_cases less : x < y
    · rw [ite_eq_left less]
    rw [ite_eq_right less]
    cases first : compare x y with
    | lt => exact absurd (Std.compare_eq_lt.mp first) less
    | eq =>
      rw [first] at h
      rw [ite_eq_left (Std.compare_eq_iff_eq.mp first)]
      exact le_of_lt h
    | gt => rw [first] at h; cases h

/-- The message of the branch, in the order given by the comparison. -/
theorem Result.branch (h : Result a b ret) :
    tapBranchHash a b = taggedHash "TapBranch"
      (if (ret.truncate 32).toInt < 0 then a ++ b else b ++ a) := by
  unfold Result at h
  split
  · next neg =>
    have lt : compare a b = .lt := by rw [← h]; exact Int.compare_eq_lt.mpr neg
    rw [tapBranchHash, ite_eq_left (le_of_lt lt)]
  · next pos =>
    rw [tapBranchHash_comm]
    have le : bytesLe b a = true := by
      cases other : compare a b with
      | lt => rw [other] at h; exact absurd (Int.compare_eq_lt.mp h) pos
      | eq =>
        obtain rfl := Std.compare_eq_iff_eq.mp other
        exact (Script.Taproot.bytesLe_total a a).elim id id
      | gt => exact le_of_lt (Std.OrientedCmp.lt_of_gt other)
    rw [tapBranchHash, ite_eq_left le]

end BtcLean.Impl.ISA.Core.Memcmp
