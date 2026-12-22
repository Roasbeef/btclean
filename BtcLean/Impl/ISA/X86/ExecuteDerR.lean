import BtcLean.Impl.ISA.X86.ExecuteDerS

/-!
  # x86-64 DERSIG checks on R

  Once the two lengths agree with the body, the first INTEGER must
  be nonempty, nonnegative and minimally padded. Each of the three
  branches that permits the first integer reaches the same S check.

  Checked claims:
  * Each R failure selects its own measured error block.
  * Every other path checks S with the same two lengths and body.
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

/-- The R tag and integer checks take their designated failure branches
or reach the S checks with the two lengths still in registers. -/
theorem checkDerR
    (code : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (bytes : DerInput p m (r 3) sig) (lo : 9 ≤ sig.length) (hi : sig.length ≤ 73)
    (size : r 1 = word (sig.length - 1))
    (nr : r 6 = word (lenR sig)) (ns : r 8 = word (lenS sig))
    (fit : lenR sig + lenS sig + 7 = sig.length) :
    CheckedArrives p ⟨btcdAMD64CheckSignatureEncodingBase + 169, r, f, m, fs⟩
      (DerExit m (r 4) (r 5) (r 14) fs (r 46) (r 47) (r 2) (checkR sig)) := by
  unfold checkR
  obtain ⟨rdTag, valTag⟩ := bytes 2 (by omega)
  rw [show word 2 = (2 : Word) from rfl] at rdTag valTag
  x86_block code
  simp only [zeroAdd]
  refine ⟨rdTag, ?_⟩
  rw [valTag]
  have test := derTag sig 2 (tag := 2) (by decide)
  rw [show word 2 = (2 : BitVec 8).zeroExtend 64 from rfl] at test
  by_cases wrong : value sig 2 ≠ 2
  · rw [ite_eq_left (test.mpr wrong), ite_eq_left wrong]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => wrong (test.mp h)), ite_eq_right wrong]
  x86_block code
  rw [nr]
  have empty := emptyTest (lengths sig).1
  by_cases zero : lenR sig = 0
  · rw [ite_eq_left (empty.mpr zero), ite_eq_left zero]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => zero (empty.mp h)), ite_eq_right zero]
  obtain ⟨rdFirst, valFirst⟩ := bytes 4 (by omega)
  rw [show word 4 = (4 : Word) from rfl] at rdFirst valFirst
  x86_block code
  simp only [zeroAdd]
  refine ⟨rdFirst, ?_⟩
  rw [valFirst]
  have sign := derSign sig 4
  by_cases negative : 128 ≤ value sig 4
  · rw [ite_eq_left (sign.mpr negative), ite_eq_left negative]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => negative (sign.mp h)), ite_eq_right negative]
  x86_block code
  rw [nr]
  have count := singleTest (lengths sig).1
  by_cases single : lenR sig ≤ 1
  · rw [ite_eq_left (count.mpr single), ite_eq_right (fun h => (not_lt.mpr single) h.1)]
    exact checkDerS code ex bytes lo hi size nr ns fit
  rw [ite_eq_right (fun h => single (count.mp h))]
  x86_block code
  have first := derNonzero sig 4
  by_cases nonzero : value sig 4 ≠ 0
  · rw [ite_eq_left (first.mpr nonzero), ite_eq_right (fun h => nonzero h.2.1)]
    exact checkDerS code ex bytes lo hi size nr ns fit
  rw [ite_eq_right (fun h => nonzero (first.mp h))]
  obtain ⟨rdSecond, valSecond⟩ := bytes 5 (by omega)
  rw [show word 5 = (5 : Word) from rfl] at rdSecond valSecond
  x86_block code
  simp only [zeroAdd]
  refine ⟨rdSecond, ?_⟩
  rw [valSecond]
  have second := derSign sig 5
  by_cases needed : 128 ≤ value sig 5
  · rw [ite_eq_left (second.mpr needed), ite_eq_right (fun h => (not_lt.mpr needed) h.2.2)]
    exact checkDerS code ex bytes lo hi size nr ns fit
  rw [ite_eq_right (fun h => needed (second.mp h)),
    ite_eq_left ⟨lt_of_not_ge single, not_ne_iff.mp nonzero, lt_of_not_ge needed⟩]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
