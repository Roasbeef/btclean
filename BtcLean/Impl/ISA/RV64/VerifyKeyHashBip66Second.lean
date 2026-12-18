import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Padding

/-!
  # The second INTEGER in the RV64 strict checker

  The first length fixes both addresses used for the second
  field. The previously checked total excludes reads past the
  method byte, including a zero-length INTEGER.

  Checked claims:
  * The header and sign tests use the original bytes.
  * All four second-field tests yield the returned encoding bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open Tokenizer (word)
open BtcLean.Secp256k1

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m : Memory} {p : Word} {xs : List UInt8}
  {i j a b : Nat} {ok : Bool}

/-- The second INTEGER must be nonnegative and use the shortest
allowed padding. The earlier size check supplies both byte bounds. -/
def secondOk (xs : List UInt8) (a b : Nat) : Bool :=
  if 128 ≤ octet xs (a + 6) then false else paddingOk xs a b

/-- The checked second sign byte either rejects the signature or
supplies the exact operand of the remaining padding test. -/
theorem secondSign (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (offset : q 6 = word (a + 7)) (len : q 16 = word b)
    (first : q 12 = word a) (zero : q 10 = 0) (pos : b ≠ 0)
    (total : a + b + 7 = xs.length) (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 190, q, m⟩
      (Decision r m (secondOk xs a b)) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨available, seen⟩ := data (a + 6) (by omega)
  rv_window mapped ex
  have sum : ((word a + 6).truncate 32).signExtend 64 = word (a + 6) :=
    plusWord (i := a) (j := 6) (by omega)
  rw [ptr, first, sum, lowWord (by omega),
    BitVec.add_comm (word (a + 6)), seen]
  refine ⟨available, ?_⟩
  rw [negative (octet_lt _ _)]
  unfold secondOk
  by_cases bad : 128 ≤ octet xs (a + 6)
  · rw [ite_eq_left (decide_eq_true bad), ite_eq_left bad]
    exact ⟨_, .refl, rfl, live, zero, rfl⟩
  rw [ite_eq_right (by simpa only [decide_eq_true_eq] using bad), ite_eq_right bad]
  refine padding ⟨mapped, ex⟩ ?_ data ?_ ?_ ?_ rfl pos total small
  · exact live
  · exact ptr
  · exact offset
  exact len

/-- The second tag must be that of an INTEGER with a nonempty
payload before either sign or padding can be inspected. -/
def secondFieldOk (xs : List UInt8) (a b : Nat) : Bool :=
  if octet xs (a + 4) ≠ 2 then false
  else if b = 0 then false
  else secondOk xs a b

/-- All paths after checking the first INTEGER agree with the
independent second tag, length, sign and padding tests. -/
theorem secondField (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (offset : q 6 = word (a + 7)) (len : q 16 = word b)
    (first : q 12 = word a)
    (total : a + b + 7 = xs.length) (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 164, q, m⟩
      (Decision r m (secondFieldOk xs a b)) := by
  obtain ⟨mapped, ex⟩ := image
  obtain ⟨available, seen⟩ := data (a + 4) (by omega)
  rv_window mapped ex
  have sum : ((word a + 4).truncate 32).signExtend 64 = word (a + 4) :=
    plusWord (i := a) (j := 4) (by omega)
  rw [ptr, first, sum, lowWord (by omega),
    BitVec.add_comm (word (a + 4)), seen]
  refine ⟨available, ?_⟩
  unfold secondFieldOk
  by_cases tag : octet xs (a + 4) ≠ 2
  · have bad : (word (octet xs (a + 4)) != 2) = true := by
      have := octet_lt xs (a + 4)
      simp [bne_iff_ne, ← BitVec.toNat_inj, word]
      omega
    rw [ite_eq_left bad, ite_eq_left tag]
    exact ⟨_, .refl, rfl, live, rfl, rfl⟩
  rw [not_ne_iff.mp tag, ite_eq_right (by decide), ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len]
  by_cases pos : b = 0
  · subst b
    rw [ite_eq_left (by decide), ite_eq_left rfl]
    exact ⟨_, .refl, rfl, live, rfl, rfl⟩
  have ne : ¬(word b == 0) = true := by
    intro h
    have t := congrArg BitVec.toNat (beq_iff_eq.mp h)
    simp [word] at t
    omega
  rw [ite_eq_right ne, ite_eq_right pos]
  refine secondSign ⟨mapped, ex⟩ ?_ data ?_ ?_ ?_ ?_ rfl pos total small
  · exact live
  · exact ptr
  · exact offset
  · exact len
  exact first

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
