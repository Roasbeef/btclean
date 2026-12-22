import BtcLean.Impl.ISA.X86.ExecuteDerInput

/-!
  # x86-64 DERSIG checks on S

  The sum of the two measured integer lengths bounds each read.
  The checker can read the second content byte only when S has at
  least two bytes and its first byte is zero.

  Checked claims:
  * The tag, length, sign and padding tests select the measured
    error blocks or reach LOW_S with the original flags.
  * Both array bounds checks skip the panic branch.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open Spend Spend.DerFailure

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {sig : List UInt8}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem commute (x y z : Word) : x + (y + z) = y + (x + z) := by
  rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc]

/-- The S checks account for both dynamic array bounds and reach exactly
the error selected by the S predicate or the LOW_S test. -/
theorem checkDerS
    (code : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (bytes : DerInput p m (r 3) sig) (lo : 9 ≤ sig.length) (hi : sig.length ≤ 73)
    (size : r 1 = word (sig.length - 1))
    (nr : r 6 = word (lenR sig)) (ns : r 8 = word (lenS sig))
    (fit : lenR sig + lenS sig + 7 = sig.length) :
    CheckedArrives p ⟨btcdAMD64CheckSignatureEncodingBase + 293, r, f, m, fs⟩
      (DerExit m (r 4) (r 5) (r 14) fs (r 46) (r 47) (r 2) (checkS sig)) := by
  unfold checkS
  obtain ⟨rdTag, valTag⟩ := bytes (lenR sig + 4) (by omega)
  rw [word, BitVec.ofNat_add, show BitVec.ofNat 64 4 = (4 : Word) from rfl] at rdTag valTag
  x86_block code
  simp only [zeroAdd, nr, commute (word (lenR sig)) (r 3)]
  refine ⟨rdTag, ?_⟩
  rw [valTag]
  have test := derTag sig (lenR sig + 4) (tag := 2) (by decide)
  rw [show word 2 = (2 : BitVec 8).zeroExtend 64 from rfl] at test
  by_cases wrong : value sig (lenR sig + 4) ≠ 2
  · rw [ite_eq_left (test.mpr wrong), ite_eq_left wrong]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => wrong (test.mp h)), ite_eq_right wrong]
  x86_block code
  rw [ns]
  have empty := emptyTest (lengths sig).2
  by_cases zero : lenS sig = 0
  · rw [ite_eq_left (empty.mpr zero), ite_eq_left zero]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => zero (empty.mp h)), ite_eq_right zero]
  have okFirst := beforeEnd hi 6 (by omega)
  x86_block code
  simp only [zeroAdd, nr, size]
  rw [ite_eq_right (by
    rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    exact fun h => (not_le.mpr okFirst) (h.elim le_of_lt le_of_eq))]
  obtain ⟨rdFirst, valFirst⟩ := bytes (lenR sig + 6) (by omega)
  rw [word, BitVec.ofNat_add, show BitVec.ofNat 64 6 = (6 : Word) from rfl] at rdFirst valFirst
  x86_block code
  simp only [zeroAdd, nr, commute (word (lenR sig)) (r 3)]
  refine ⟨rdFirst, ?_⟩
  rw [valFirst]
  have sign := derSign sig (lenR sig + 6)
  by_cases negative : 128 ≤ value sig (lenR sig + 6)
  · rw [ite_eq_left (sign.mpr negative), ite_eq_left negative]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => negative (sign.mp h)), ite_eq_right negative]
  x86_block code
  rw [ns]
  have count := singleTest (lengths sig).2
  by_cases single : lenS sig ≤ 1
  · rw [ite_eq_left (count.mpr single), ite_eq_right (fun h => (not_lt.mpr single) h.1)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => single (count.mp h))]
  x86_block code
  have first := derNonzero sig (lenR sig + 6)
  by_cases nonzero : value sig (lenR sig + 6) ≠ 0
  · rw [ite_eq_left (first.mpr nonzero), ite_eq_right (fun h => nonzero h.2.1)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => nonzero (first.mp h))]
  have okSecond := beforeEnd hi 7 (by omega)
  x86_block code
  simp only [zeroAdd, nr, size]
  rw [ite_eq_right (by
    rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    exact fun h => (not_le.mpr okSecond) (h.elim le_of_lt le_of_eq))]
  obtain ⟨rdSecond, valSecond⟩ := bytes (lenR sig + 7) (by omega)
  rw [word, BitVec.ofNat_add, show BitVec.ofNat 64 7 = (7 : Word) from rfl] at rdSecond valSecond
  x86_block code
  simp only [zeroAdd, nr, commute (word (lenR sig)) (r 3)]
  refine ⟨rdSecond, ?_⟩
  rw [valSecond]
  have second := derSign sig (lenR sig + 7)
  by_cases needed : 128 ≤ value sig (lenR sig + 7)
  · rw [ite_eq_left (second.mpr needed), ite_eq_right (fun h => (not_lt.mpr needed) h.2.2)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => needed (second.mp h)),
    ite_eq_left ⟨lt_of_not_ge single, not_ne_iff.mp nonzero, lt_of_not_ge needed⟩]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
