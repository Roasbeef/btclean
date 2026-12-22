import BtcLean.Impl.ISA.RV64.ExecuteDerR

/-!
  # RV64 DERSIG tag and length checks

  The two S offsets are distinct failure sites. Only after both
  bounds checks may a load read the S length. The two measured
  lengths then determine whether the integer checks may start.

  Checked claims:
  * The header and length checks cannot touch the hash type.
  * Every in-range DER body reaches exactly its selected branch.
  * All checks preserve the stack, thread and argument flags.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.Tokenizer
open Spend Spend.DerFailure

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sig : List UInt8}

/-- On an in-range body, the complete linked content check selects its
actual error block or the LOW_S test without modifying memory. -/
theorem checkDerBody
    (code : Mapped btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding m)
    (ex : TextAccess p btcdRV64CheckSignatureEncodingBase
      btcdRV64CheckSignatureEncoding.size)
    (bytes : DerInput p m (r 11) sig) (lo : 9 ≤ sig.length) (hi : sig.length ≤ 73)
    (size : r 12 = word (sig.length - 1)) :
    CheckedArrives p ⟨btcdRV64CheckSignatureEncodingBase + 90, r, m⟩
      (DerExit m (r 2) (r 27) (r 5) (contents sig)) := by
  unfold contents
  obtain ⟨rdTag, valTag⟩ := bytes 0 (by omega)
  rw [show word 0 = 0#64 from rfl, BitVec.add_zero] at rdTag valTag
  rv_block code
  refine ⟨rdTag, ?_⟩
  rw [valTag]
  rw [bne_comm]
  have test := derTag sig 0 (tag := 48) (by decide)
  rw [show word 48 = (48 : Word) from rfl] at test
  by_cases wrong : value sig 0 ≠ 48
  · rw [ite_eq_left (test.mpr wrong), ite_eq_left wrong]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => wrong (test.mp h)), ite_eq_right wrong]
  obtain ⟨rdSize, valSize⟩ := bytes 1 (by omega)
  rw [show word 1 = (1 : Word) from rfl] at rdSize valSize
  rv_block code
  refine ⟨rdSize, ?_⟩
  rw [valSize]
  rw [size]
  have total := totalTest lo hi
  by_cases bad : value sig 1 ≠ sig.length - 3
  · rw [ite_eq_left (total.mpr bad), ite_eq_left bad]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => bad (total.mp h)), ite_eq_right bad]
  obtain ⟨rdR, valR⟩ := bytes 3 (by omega)
  rw [show word 3 = (3 : Word) from rfl] at rdR valR
  rv_block code
  refine ⟨rdR, ?_⟩
  rw [valR]
  rw [size, ← lenR]
  have tagBound := offsetTest hi 4 (by decide)
  rw [show word 4 = (4 : Word) from rfl] at tagBound
  by_cases noTag : lenR sig + 4 ≥ sig.length - 1
  · rw [ite_eq_left (tagBound.mpr noTag), ite_eq_left noTag]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => noTag (tagBound.mp h)), ite_eq_right noTag]
  rv_block code
  rw [size]
  have sizeBound := offsetTest hi 5 (by decide)
  rw [show word 5 = (5 : Word) from rfl] at sizeBound
  by_cases noLength : lenR sig + 5 ≥ sig.length - 1
  · rw [ite_eq_left (sizeBound.mpr noLength), ite_eq_left noLength]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => noLength (sizeBound.mp h)), ite_eq_right noLength]
  obtain ⟨rdS, valS⟩ := bytes (5 + lenR sig) (by omega)
  rw [word, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 5),
    show BitVec.ofNat 64 5 = (5 : Word) from rfl]
    at rdS valS
  rv_block code
  rw [← BitVec.add_assoc, BitVec.add_comm _ (r 11)]
  refine ⟨rdS, ?_⟩
  rw [valS, size, ← lenS]
  have sum := sumTest lo hi
  by_cases mismatch : lenR sig + lenS sig + 7 ≠ sig.length
  · rw [ite_eq_left (sum.mpr mismatch), ite_eq_left mismatch]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right (fun h => mismatch (sum.mp h)), ite_eq_right mismatch]
  exact checkDerR code ex bytes lo hi size rfl rfl rfl (not_ne_iff.mp mismatch)

end BtcLean.Impl.ISA.RV64.Execute
