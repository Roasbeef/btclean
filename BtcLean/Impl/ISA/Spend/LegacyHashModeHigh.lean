import BtcLean.Impl.ISA.Spend.LegacyHashModeFields
import BtcLean.Impl.ISA.Spend.LegacyHashModeBlocks

/-!
  # Signed examples for isolated SINGLE and 0xff

  The public test key and nonce stay fixed. The signing equation
  uses the full final method byte for each computed digest.

  Checked claims:
  * The independent Script check accepts both concrete signatures.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script

set_option maxRecDepth 65536


/-- The double SHA-256 of the 108-byte message for ANYONECANPAY with present SINGLE. -/
def modeOneInputSelectedDigest : List UInt8 :=
  [214, 142, 113, 137, 78, 223, 42, 185, 208, 13, 102, 24, 164, 104, 87, 166,
    233, 66, 244, 67, 217, 145, 166, 234, 66, 149, 205, 122, 169, 126, 181, 209]

private theorem modeOneInputSelectedHash :
    (Sighash.digest (modeMessage 0x83)).bytes = modeOneInputSelectedDigest := by
  refine modeDigest #[0x675c8cd3, 0x2b1c6a71, 0x6ed74b4f, 0x32c083b6,
      0x3ce8b7df, 0x8331b64c, 0x4c450b31, 0xa839c1c2] ?_ (by decide +kernel)
  refine modeBlock #[0xeaf428fb, 0xcee65947, 0x6c0d0da6, 0x028045d7,
      0x6feb271b, 0xddbfaf37, 0x1f9e0f46, 0xd97696a7]
    (by decide +kernel) (by decide +kernel) ?_
  decide +kernel

private def modeOneInputSelectedSecond : Nat :=
  0x504cd80848bbe66625adc8ae72ef62af3130143858172f87dcb5f048f0408c28

/-- The two pushes contain a signature for ANYONECANPAY with present SINGLE
and the original generator key. -/
def modeOneInputSelected : Fixture :=
  modeSource 0x83 modeOneInputSelectedSecond (by decide +kernel)

/-- The signing bytes and signature for ANYONECANPAY with present SINGLE
give a passing independent verdict on input two. -/
theorem modeOneInputSelected_accepts :
    (modeMessage 0x83).length = 108 ∧
    ModeFields modeOneInputSelected 0x83 modeOneInputSelectedDigest ∧
    scriptCheck .none allCoins 2 (modeTx modeOneInputSelected) = true := by
  refine ⟨by decide +kernel,
    modeSource_accepts (method := 0x83) (second := modeOneInputSelectedSecond) (by decide +kernel)
      ?_ ?_ modeOneInputSelectedHash ?_⟩ <;> decide +kernel

/-- The double SHA-256 of the 120-byte message for the full 0xff method byte. -/
def modeHighBitsDigest : List UInt8 :=
  [28, 152, 180, 68, 139, 98, 214, 59, 159, 29, 178, 212, 49, 84, 12, 124,
    169, 244, 223, 171, 213, 209, 62, 94, 237, 209, 184, 93, 167, 238, 7, 211]

private theorem modeHighBitsHash :
    (Sighash.digest (modeMessage 0xff)).bytes = modeHighBitsDigest := by
  refine modeDigest #[0xd0b51931, 0x4f32f937, 0xa0516549, 0xceed47b6,
      0xf48fd845, 0x457ac28c, 0x07ab9b48, 0xae89bb32] ?_ (by decide +kernel)
  refine modeBlock #[0xeaf428fb, 0xcee65947, 0x6c0d0da6, 0x028045d7,
      0x6feb271b, 0xddbfaf37, 0x1f9e0f46, 0xd97696a7]
    (by decide +kernel) (by decide +kernel) ?_
  refine modeBlock #[0xc49bb0c8, 0x9f112b8a, 0x79eab07f, 0x828d55bf,
      0x8cc1f6c6, 0xe761e16e, 0xb731e694, 0x7f46e895]
    (by decide +kernel) (by decide +kernel) ?_
  decide +kernel

private def modeHighBitsSecond : Nat :=
  0x96571ac3853f91e7f4be1569ffdb1783ac90dc87039f673847c439b8bee61f6b

/-- The two pushes contain a signature for the full 0xff method byte
and the original generator key. -/
def modeHighBits : Fixture :=
  modeSource 0xff modeHighBitsSecond (by decide +kernel)

/-- The signing bytes and signature for the full 0xff method byte
give a passing independent verdict on input two. -/
theorem modeHighBits_accepts :
    (modeMessage 0xff).length = 120 ∧
    ModeFields modeHighBits 0xff modeHighBitsDigest ∧
    scriptCheck .none allCoins 2 (modeTx modeHighBits) = true := by
  refine ⟨by decide +kernel,
    modeSource_accepts (method := 0xff) (second := modeHighBitsSecond) (by decide +kernel)
      ?_ ?_ modeHighBitsHash ?_⟩ <;> decide +kernel

end BtcLean.Impl.ISA.Spend.LegacyHashExample
