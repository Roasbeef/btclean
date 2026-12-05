import BtcLean.Block.BlockHash
import BtcLean.Consensus.Rule
import BtcLean.Consensus.Pow.Params
/-!
  # The proof-of-work check

  Bitcoin Core v28.0's `CheckProofOfWork` (`src/pow.cpp:137-154`) decodes a
  header's `nBits` with `SetCompact` and rejects it when the target is
  negative, zero, overflowing, or above `powLimit`
  (`src/pow.cpp:143-147`). Later Core releases factor this range check into
  a function `DeriveTarget`; `PowParams.deriveTarget` is that check, returning
  the target when it passes. The check then compares the block hash, read as
  a 256-bit number, with the target, and accepts when the hash is at most the
  target (`src/pow.cpp:150-151`). Core calls it from `CheckBlockHeader`
  (`src/validation.cpp:3912`).

  Byte order: a `Hash256` holds the 32 digest bytes in the order SHA-256
  emits them, which is the order `uint256` stores them. Core reads the hash as
  a number with `UintToArith256` (`src/arith_uint256.cpp:225-231`), which
  reads 32-bit little-endian words from the front, the lowest word first.
  That is the little-endian reading of all 32 bytes: byte `i` has weight
  `256 ^ i`. `hashToNat` is that reading. The familiar display hex is the
  bytes reversed, so its leading zeros are the high bytes of this number.

  `PowParams.proofOfWorkRule` packages the check as a `Consensus.Rule` over a
  header, given the parameters.

  Checked claims:

  * `hashToNat_lt`: a hash read as a number is below `2 ^ 256`.
  * `PowParams.deriveTarget_eq_some_iff`: the range check passes with target
    `t` exactly when `t` is the decoded value, the negative and overflow
    flags are clear, `t` is positive, and `t` is at most the limit.
  * `PowParams.checkProofOfWork_iff`: the check accepts exactly when the range
    check passes and the hash is at most the target.
  * `PowParams.hashToNat_le_powLimit_of_checkProofOfWork`: a hash that passes
    the check is at most the limit.
  * `PowParams.proofOfWorkRule`: the checked rule over a header.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

namespace Pow

/-- A hash read as a 256-bit number the way `UintToArith256` reads it: little
endian, the first byte least significant. -/
def hashToNat (hash : Hash256) : Nat :=
  hash.bytes.foldr (fun b acc => b.toNat + 256 * acc) 0

private theorem foldr_lt (bs : List UInt8) :
    bs.foldr (fun b acc => b.toNat + 256 * acc) 0 < 256 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    have hb := b.toNat_lt
    generalize bs.foldr (fun b acc => b.toNat + 256 * acc) 0 = a at ih
    generalize (256 : Nat) ^ bs.length = x at ih
    have : (UInt8.size : Nat) = 256 := rfl
    omega

/-- A hash read as a number is below `2 ^ 256`. -/
theorem hashToNat_lt (hash : Hash256) : hashToNat hash < 2 ^ 256 := by
  have := foldr_lt hash.bytes
  rw [Hash256.bytes, hash.length_val] at this
  simpa [hashToNat] using lt_of_lt_of_le this (by norm_num)

end Pow

namespace PowParams

/-- The range check of `CheckProofOfWork`: the decoded target when the
encoding is not negative, not zero, not overflowing, and not above the limit
(Core's later `DeriveTarget`). -/
def deriveTarget (p : PowParams) (nBits : UInt32) : Option Nat :=
  if compactNegative nBits || setCompact nBits == 0 || compactOverflow nBits ||
      decide (p.powLimit < setCompact nBits) then
    none
  else
    some (setCompact nBits)

/-- `CheckProofOfWork`: the range check passes and the hash, read as a
number, is at most the target. -/
def checkProofOfWork (p : PowParams) (hash : Hash256) (nBits : UInt32) : Bool :=
  match p.deriveTarget nBits with
  | none => false
  | some target => decide (hashToNat hash ≤ target)

/-- The range check passes with target `t` exactly when `t` is the decoded
value, the negative and overflow flags are clear, `t` is positive, and `t` is
at most the limit. -/
theorem deriveTarget_eq_some_iff (p : PowParams) (nBits : UInt32) (t : Nat) :
    p.deriveTarget nBits = some t ↔
      t = setCompact nBits ∧ compactNegative nBits = false ∧ compactOverflow nBits = false ∧
        0 < t ∧ t ≤ p.powLimit := by
  unfold deriveTarget
  constructor
  · intro h
    split_ifs at h with hc
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
    obtain ⟨⟨⟨hn, hz⟩, ho⟩, hl⟩ := hc
    cases h
    exact ⟨rfl, by simpa using hn, by simpa using ho, Nat.pos_of_ne_zero hz, by omega⟩
  · rintro ⟨rfl, hn, ho, hz, hl⟩
    rw [ite_eq_right]
    simp only [hn, ho, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
    exact ⟨⟨⟨by simp, by omega⟩, by simp⟩, by omega⟩

/-- The check accepts exactly when the range check passes with some target
and the hash, read as a number, is at most that target. -/
theorem checkProofOfWork_iff (p : PowParams) (hash : Hash256) (nBits : UInt32) :
    p.checkProofOfWork hash nBits = true ↔
      ∃ t, p.deriveTarget nBits = some t ∧ hashToNat hash ≤ t := by
  unfold checkProofOfWork
  split <;> simp_all

/-- A hash that passes the check, read as a number, is at most the limit. -/
theorem hashToNat_le_powLimit_of_checkProofOfWork {p : PowParams} {hash : Hash256}
    {nBits : UInt32} (h : p.checkProofOfWork hash nBits = true) : hashToNat hash ≤ p.powLimit := by
  obtain ⟨t, ht, hle⟩ := (p.checkProofOfWork_iff hash nBits).mp h
  exact le_trans hle ((p.deriveTarget_eq_some_iff nBits t).mp ht).2.2.2.2

/-- The proof-of-work rule over a header: the range check of its `nBits`
passes and its hash, read as a number, is at most the target. -/
def proofOfWorkRule (p : PowParams) : Rule BlockHeader where
  Holds header := ∃ t, p.deriveTarget header.bits = some t ∧ hashToNat header.hash ≤ t
  check header := p.checkProofOfWork header.hash header.bits
  check_iff header := p.checkProofOfWork_iff header.hash header.bits

end PowParams

end BtcLean.Consensus
