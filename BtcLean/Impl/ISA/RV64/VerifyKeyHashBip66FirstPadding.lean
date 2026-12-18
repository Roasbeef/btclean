import BtcLean.Impl.ISA.RV64.VerifyKeyHashBip66Second

/-!
  # The first RV64 INTEGER padding byte

  A multibyte first field with a zero sign byte needs another
  load. Here the compiler uses a signed byte load before the
  branch, unlike the unsigned load in the second field.

  Checked claims:
  * The signed byte comparison agrees with its top bit.
  * All first-field padding paths reach the correct decision.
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

/-- Reading a byte with sign extension sets the nonnegative
comparison exactly when its unsigned value is below 128. -/
theorem signedByte (x : BitVec 8) :
    decide ((0 : Word).toInt ≤ (x.signExtend 64).toInt) = decide (x.toNat < 128) := by
  decide +revert +kernel

private theorem byteNat {a : Word} (seen : readLE m a 1 = word i) (size : i < 256) :
    (m a).toNat = i := by
  rw [readByte] at seen
  have eq := congrArg BitVec.toNat seen
  rw [BitVec.toNat_setWidth_of_le (by decide), word, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at eq
  exact eq

/-- A first INTEGER longer than one byte may start with a zero
only when it is needed by the sign of the following byte. -/
def firstPaddingOk (xs : List UInt8) (a b : Nat) : Bool :=
  if a > 1 ∧ octet xs 4 = 0 ∧ octet xs 5 < 128 then false else secondFieldOk xs a b

/-- At the first sign-padding branch the actual first length
and sign byte determine whether offset five must be read. -/
theorem firstPadding (image : Linked m) (live : Live r q) (data : Input m p xs)
    (ptr : q 15 = p) (offset : q 6 = word (a + 7)) (len : q 16 = word b)
    (first : q 12 = word a) (count : q 28 = word a) (head : q 13 = word (octet xs 4))
    (zero : q 10 = 0) (pos : a ≠ 0) (total : a + b + 7 = xs.length)
    (small : xs.length ≤ 73) :
    CheckedArrives permissions ⟨coreRV64IsValidSignatureEncodingBase + 148, q, m⟩
      (Decision r m (firstPaddingOk xs a b)) := by
  obtain ⟨mapped, ex⟩ := image
  have next := fun (g : Nat → Word) (held : Live r g) (base : g 15 = p)
      (atS : g 6 = word (a + 7)) (sz : g 16 = word b) (atR : g 12 = word a) =>
    secondField ⟨mapped, ex⟩ held data base atS sz atR total small
  rv_window mapped ex
  rw [count]
  unfold firstPaddingOk
  by_cases one : a = 1
  · rw [one, ite_eq_left (by decide), ite_eq_right (fun h => by omega), ← one]
    exact next _ live ptr offset len first
  have ne : ¬(word a == 1) = true := by
    intro h
    have t := congrArg BitVec.toNat (beq_iff_eq.mp h)
    simp [word] at t
    omega
  rw [ite_eq_right ne]
  rv_window mapped ex
  rw [head]
  by_cases pad : octet xs 4 = 0
  · rw [pad, ite_eq_right (by decide)]
    rv_window mapped ex
    obtain ⟨access, read⟩ := data 5 (by omega)
    rw [ptr]
    refine ⟨access, ?_⟩
    have eq : (m (p + 5)).toNat = octet xs 5 := byteNat read (octet_lt _ _)
    rw [signedByte, eq]
    by_cases high : octet xs 5 < 128
    · rw [ite_eq_left (decide_eq_true high), ite_eq_left ⟨by omega, high⟩]
      exact ⟨_, .refl, rfl, live, zero, rfl⟩
    rw [ite_eq_right (by simpa only [decide_eq_true_eq] using high),
      ite_eq_right (fun h => high h.2)]
    exact next _ live ptr offset len first
  have different : (word (octet xs 4) != 0) = true := by
    have := octet_lt xs 4
    simp [bne_iff_ne, ← BitVec.toNat_inj, word]
    omega
  rw [ite_eq_left different, ite_eq_right (fun h => pad h.2.1)]
  exact next _ live ptr offset len first

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Bip66
