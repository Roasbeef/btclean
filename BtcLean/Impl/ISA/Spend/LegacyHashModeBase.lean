import BtcLean.Impl.ISA.Spend.LegacyHashModeFields
import BtcLean.Impl.ISA.Spend.LegacyHashModeBlocks

/-!
  # Signed examples for default and ALL

  The public test key and nonce stay fixed. The signing equation
  uses the full final method byte for each computed digest.

  Checked claims:
  * The independent Script check accepts both concrete signatures.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script

set_option maxRecDepth 65536


/-- The double SHA-256 of the 202-byte message for legacy default mode zero. -/
def modeFallbackDigest : List UInt8 :=
  [97, 72, 71, 253, 181, 162, 216, 26, 64, 92, 17, 241, 218, 197, 14, 113,
    105, 0, 65, 138, 165, 141, 119, 63, 50, 220, 153, 165, 241, 119, 84, 250]

private theorem modeFallbackHash :
    (Sighash.digest (modeMessage 0)).bytes = modeFallbackDigest := by
  refine modeDigest #[0xff71ea9e, 0x175d3376, 0x2cbceac6, 0x8cd3b3ba,
      0xbcd845a7, 0xc91fc745, 0xb140c885, 0x917f78e4] ?_ (by decide +kernel)
  refine modeBlock #[0x17451518, 0x75254df1, 0x8b882b9e, 0x55541133,
      0x38571e13, 0x95889c89, 0x9e761347, 0xcb2e04d2]
    (by decide +kernel) (by decide +kernel) ?_
  refine modeBlock #[0x30861b83, 0xfd16cc18, 0xc691674d, 0xfd4ec6e7,
      0x00d953a4, 0xfcc18ae6, 0xb5b2c228, 0x04cbfe80]
    (by decide +kernel) (by decide +kernel) ?_
  refine modeBlock #[0x90f27917, 0x43ad8523, 0xdc8fcf49, 0x9544068a,
      0x6e6cf749, 0x484e7d2e, 0x35ed859f, 0xe45782ab]
    (by decide +kernel) (by decide +kernel) ?_
  decide +kernel

private def modeFallbackSecond : Nat :=
  0xdb06ae7caf7f93c695fc7487a94c19786b9c3e65d35ba0188ccf1b01086f6c92

/-- The two pushes contain a signature for legacy default mode zero
and the original generator key. -/
def modeFallback : Fixture :=
  modeSource 0 modeFallbackSecond (by decide +kernel)

/-- The signing bytes and signature for legacy default mode zero
give a passing independent verdict on input two. -/
theorem modeFallback_accepts :
    (modeMessage 0).length = 202 ∧
    ModeFields modeFallback 0 modeFallbackDigest ∧
    scriptCheck .none allCoins 2 (modeTx modeFallback) = true := by
  refine ⟨by decide +kernel,
    modeSource_accepts (method := 0) (second := modeFallbackSecond) (by decide +kernel)
      ?_ ?_ modeFallbackHash ?_⟩ <;> decide +kernel

/-- The double SHA-256 of the 202-byte message for ALL. -/
def modeStandardDigest : List UInt8 :=
  [95, 145, 232, 224, 24, 61, 224, 129, 60, 235, 238, 0, 65, 96, 177, 48,
    241, 207, 120, 222, 149, 222, 234, 72, 232, 132, 213, 163, 235, 1, 221, 201]

private theorem modeStandardHash :
    (Sighash.digest (modeMessage 1)).bytes = modeStandardDigest := by
  refine modeDigest #[0x1626d220, 0x87df966e, 0xd565b87a, 0x5f8286e1,
      0x175d1161, 0xa7cfeec0, 0x3c2ee8aa, 0xfc0b24f5] ?_ (by decide +kernel)
  refine modeBlock #[0x17451518, 0x75254df1, 0x8b882b9e, 0x55541133,
      0x38571e13, 0x95889c89, 0x9e761347, 0xcb2e04d2]
    (by decide +kernel) (by decide +kernel) ?_
  refine modeBlock #[0x30861b83, 0xfd16cc18, 0xc691674d, 0xfd4ec6e7,
      0x00d953a4, 0xfcc18ae6, 0xb5b2c228, 0x04cbfe80]
    (by decide +kernel) (by decide +kernel) ?_
  refine modeBlock #[0x90f27917, 0x43ad8523, 0xdc8fcf49, 0x9544068a,
      0x6e6cf749, 0x484e7d2e, 0x35ed859f, 0xe45782ab]
    (by decide +kernel) (by decide +kernel) ?_
  decide +kernel

private def modeStandardSecond : Nat :=
  0xd9504f5f121a9c2d928c50960fe7bc37f46b75b9c3ad1322427756ff01f9f561

/-- The two pushes contain a signature for ALL
and the original generator key. -/
def modeStandard : Fixture :=
  modeSource 1 modeStandardSecond (by decide +kernel)

/-- The signing bytes and signature for ALL
give a passing independent verdict on input two. -/
theorem modeStandard_accepts :
    (modeMessage 1).length = 202 ∧
    ModeFields modeStandard 1 modeStandardDigest ∧
    scriptCheck .none allCoins 2 (modeTx modeStandard) = true := by
  refine ⟨by decide +kernel,
    modeSource_accepts (method := 1) (second := modeStandardSecond) (by decide +kernel)
      ?_ ?_ modeStandardHash ?_⟩ <;> decide +kernel

end BtcLean.Impl.ISA.Spend.LegacyHashExample
