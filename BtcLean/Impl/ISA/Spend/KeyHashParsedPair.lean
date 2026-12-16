import BtcLean.Impl.ISA.Core.SecpPair
import BtcLean.Impl.ISA.Spend.KeyHashParses
import BtcLean.Impl.ISA.Spend.KeyShape

/-!
  # Common parser conditions for a full-width signature

  The linked Core proof splits the two 32-byte fields, while the
  btcd proof tests the independent signature parser. The same field
  hypotheses suffice for both.

  Checked claims:
  * The nonzero heads make both full-width integers positive.
  * Within the group order, the parser accepts exactly these fields.
  * A parsed SEC1 key has the length required by the linked checker.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Secp256k1

private theorem positiveField {xs : List UInt8} (len : xs.length = 32)
    (first : xs.head? ≠ some 0) : 0 < natOfBytes xs := by
  cases xs with
  | nil => contradiction
  | cons b rest =>
    have nonzero : 0 < b.toNat := by
      have ne : b ≠ 0 := by simpa using first
      exact Nat.pos_of_ne_zero fun eq => ne (UInt8.toNat_inj.mp eq)
    rw [Der.natOfBytes_cons]
    exact Nat.add_pos_left (Nat.mul_pos nonzero (Nat.pow_pos (by decide))) _

/-- Two 32-byte fields with nonzero heads below the group order
satisfy the independent legacy signature parser. -/
theorem parsedFields {body left right : List UInt8} (pair : Core.SecpParse.Pair32 body left right)
    (first : left.head? ≠ some 0) (second : right.head? ≠ some 0)
    (lo : natOfBytes left < groupOrder) (hi : natOfBytes right < groupOrder) :
    signatureParses body = true := by
  rw [signatureParses, pair.scalars lo hi]
  exact decide_eq_true ⟨positiveField pair.1 first, lo, positiveField pair.2.1 second, hi⟩

/-- The independent key parser's success implies the checker's initial
length test for the same exact bytes. -/
theorem parsedShape {key : List UInt8} (ok : keyParses key = true) : HasKeyShape key := by
  unfold keyParses at ok
  cases found : parseSec1 key with
  | none => simp [found] at ok
  | some _ => exact keyShape_of_parse found

end BtcLean.Impl.ISA.Spend.KeyHashFixture
