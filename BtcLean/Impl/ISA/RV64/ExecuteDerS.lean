import BtcLean.Impl.ISA.RV64.ExecuteDerInput

/-!
  # RV64 DERSIG checks on S

  The sum of the two measured integer lengths bounds each read.
  The checker can read the second content byte only when S has at
  least two bytes and its first byte is zero.

  Checked claims:
  * The tag, length, sign and padding tests select the measured
    error blocks or reach LOW_S with the original flags.
  * Both array bounds checks skip the panic branch.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open Spend Spend.DerFailure

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sig : List UInt8}

/-- The S checks account for both dynamic array bounds and reach exactly
the error selected by the S predicate or the LOW_S test. -/
theorem checkDerS
    (code : Mapped btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding m)
    (ex : TextAccess p btcdRV64CheckSignatureEncodingBase
      btcdRV64CheckSignatureEncoding.size)
    (bytes : DerInput p m (r 11) sig) (lo : 9 ≤ sig.length) (hi : sig.length ≤ 73)
    (size : r 12 = word (sig.length - 1))
    (nr : r 6 = word (lenR sig)) (ns : r 8 = word (lenS sig))
    (idx : r 7 = word (lenR sig) + 4) (tag : r 10 = 2) (one : r 14 = 1)
    (fit : lenR sig + lenS sig + 7 = sig.length) :
    CheckedArrives p ⟨btcdRV64CheckSignatureEncodingBase + 252, r, m⟩
      (DerExit m (r 2) (r 27) (r 5) (checkS sig)) := by
  unfold checkS
  obtain ⟨rdTag, valTag⟩ := bytes (lenR sig + 4) (by omega)
  rw [word, BitVec.ofNat_add, show BitVec.ofNat 64 4 = (4 : Word) from rfl] at rdTag valTag
  rv_block code
  rw [idx, BitVec.add_comm _ (r 11), tag]
  refine ⟨rdTag, ?_⟩
  rw [valTag]
  have test := derTag sig (lenR sig + 4) (tag := 2) (by decide)
  rw [show word 2 = (2 : Word) from rfl] at test
  by_cases wrong : value sig (lenR sig + 4) ≠ 2
  · rw [ite_eq_left (test.mpr wrong), ite_eq_left wrong]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => wrong (test.mp h)), ite_eq_right wrong]
  rv_block code
  rw [ns]
  have empty := emptyTest (lengths sig).2
  by_cases zero : lenS sig = 0
  · rw [ite_eq_left (empty.mpr zero), ite_eq_left zero]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => zero (empty.mp h)), ite_eq_right zero]
  have okFirst := beforeEnd hi 6 (by omega)
  rv_block code
  rw [nr, size]
  rw [ite_eq_right (by
    rw [decide_eq_true_eq]
    exact not_le.mpr okFirst)]
  obtain ⟨rdFirst, valFirst⟩ := bytes (lenR sig + 6) (by omega)
  rw [word, BitVec.ofNat_add, show BitVec.ofNat 64 6 = (6 : Word) from rfl] at rdFirst valFirst
  rv_block code
  refine ⟨rdFirst, ?_⟩
  rw [valFirst]
  have sign := derSign sig (lenR sig + 6)
  by_cases negative : 128 ≤ value sig (lenR sig + 6)
  · rw [ite_eq_left (sign.mpr negative), ite_eq_left negative]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => negative (sign.mp h)), ite_eq_right negative]
  rv_block code
  rw [ns, one]
  have count := singleTest (lengths sig).2
  by_cases single : lenS sig ≤ 1
  · rw [ite_eq_left (count.mpr single), ite_eq_right (fun h => (not_lt.mpr single) h.1)]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => single (count.mp h))]
  rv_block code
  have first := derNonzero sig (lenR sig + 6)
  by_cases nonzero : value sig (lenR sig + 6) ≠ 0
  · rw [ite_eq_left (first.mpr nonzero), ite_eq_right (fun h => nonzero h.2.1)]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => nonzero (first.mp h))]
  have okSecond := beforeEnd hi 7 (by omega)
  rv_block code
  rw [nr, size]
  rw [ite_eq_right (by
    rw [decide_eq_true_eq]
    exact not_le.mpr okSecond)]
  obtain ⟨rdSecond, valSecond⟩ := bytes (lenR sig + 7) (by omega)
  rw [word, BitVec.ofNat_add, show BitVec.ofNat 64 7 = (7 : Word) from rfl] at rdSecond valSecond
  rv_block code
  rw [← BitVec.add_assoc, BitVec.add_comm _ (r 11)]
  refine ⟨rdSecond, ?_⟩
  rw [valSecond]
  have second := derSign sig (lenR sig + 7)
  by_cases needed : 128 ≤ value sig (lenR sig + 7)
  · rw [ite_eq_left (second.mpr needed), ite_eq_right (fun h => (not_lt.mpr needed) h.2.2)]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => needed (second.mp h)),
    ite_eq_left ⟨lt_of_not_ge single, not_ne_iff.mp nonzero, lt_of_not_ge needed⟩]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
