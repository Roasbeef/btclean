import BtcLean.Impl.ISA.Spend.KeyHashEncodedAllAgreement

/-!
  # Identify strict scalar rejection before the btcd hash call

  Strict framing fixes the measured values. A zero or an
  out-of-range value takes the two btcd parser exits even
  when Core reaches the verification equation.

  Checked claims:
  * Each zero or overflowing scalar gives a negative parser test.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (StrictFields Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- A strict DER body whose significant fields include zero or
a value outside the group order fails the btcd scalar parser. -/
theorem badScalar_parse {body : List UInt8} (pair : StrictFields body left right p q)
    (bad : ¬(0 < natOfBytes left ∧ natOfBytes left < groupOrder ∧
      0 < natOfBytes right ∧ natOfBytes right < groupOrder)) :
    signatureParses body = false := by
  rw [signatureParses, pair.parse, Core.SecpParse.compactField_value,
    Core.SecpParse.compactField_value]
  by_cases small : natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder
  · rw [Core.SecpParse.keptDigits, ite_eq_left small, Core.SecpParse.keptDigits,
      ite_eq_left small.symm]
    exact decide_eq_false bad
  rw [(Core.SecpParse.reset_digits small).1, (Core.SecpParse.reset_digits small).2]
  decide +kernel

end BtcLean.Impl.ISA.Spend.KeyHashFixture
