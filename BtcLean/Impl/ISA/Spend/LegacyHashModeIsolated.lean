import BtcLean.Impl.ISA.Spend.LegacyHashModeFields
import BtcLean.Impl.ISA.Spend.LegacyHashModeBlocks

/-!
  # Signed examples for isolated ALL and NONE

  The public test key and nonce stay fixed. The signing equation
  uses the full final method byte for each computed digest.

  Checked claims:
  * The independent Script check accepts both concrete signatures.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script

set_option maxRecDepth 65536


/-- The double SHA-256 of the 120-byte message for ANYONECANPAY with ALL. -/
def modeOneInputDigest : List UInt8 :=
  [43, 112, 207, 0, 50, 91, 134, 18, 167, 108, 74, 171, 145, 232, 78, 83,
    3, 48, 163, 218, 213, 234, 7, 108, 103, 219, 74, 18, 45, 194, 180, 232]

private theorem modeOneInputHash :
    (Sighash.digest (modeMessage 0x81)).bytes = modeOneInputDigest := by
  refine modeDigest #[0xf2278f75, 0xadb1324a, 0x2a1bd8f2, 0x0d01e8db,
      0xfa609fc6, 0x6de35a84, 0xee7dbd82, 0x6fafba4a] ?_ (by decide +kernel)
  refine modeBlock #[0xeaf428fb, 0xcee65947, 0x6c0d0da6, 0x028045d7,
      0x6feb271b, 0xddbfaf37, 0x1f9e0f46, 0xd97696a7]
    (by decide +kernel) (by decide +kernel) ?_
  refine modeBlock #[0xda3591c4, 0x29646849, 0xd4342a06, 0xa66648fb,
      0x1f9bed0f, 0xd2d05bf8, 0xf88bde8d, 0x29bd5062]
    (by decide +kernel) (by decide +kernel) ?_
  decide +kernel

private def modeOneInputSecond : Nat :=
  0xa52f357f2c3841befd0cad41606f595a05cca0b603b83045c1cdcb6d44bacc80

/-- The two pushes contain a signature for ANYONECANPAY with ALL
and the original generator key. -/
def modeOneInput : Fixture :=
  modeSource 0x81 modeOneInputSecond (by decide +kernel)

/-- The signing bytes and signature for ANYONECANPAY with ALL
give a passing independent verdict on input two. -/
theorem modeOneInput_accepts :
    (modeMessage 0x81).length = 120 ∧
    ModeFields modeOneInput 0x81 modeOneInputDigest ∧
    scriptCheck .none allCoins 2 (modeTx modeOneInput) = true := by
  refine ⟨by decide +kernel,
    modeSource_accepts (method := 0x81) (second := modeOneInputSecond) (by decide +kernel)
      ?_ ?_ modeOneInputHash ?_⟩ <;> decide +kernel

/-- The double SHA-256 of the 80-byte message for ANYONECANPAY with NONE. -/
def modeOneInputOmitDigest : List UInt8 :=
  [154, 241, 67, 34, 213, 57, 205, 173, 241, 191, 118, 51, 179, 187, 131, 219,
    44, 20, 187, 2, 147, 143, 140, 135, 234, 186, 233, 69, 79, 83, 229, 165]

private theorem modeOneInputOmitHash :
    (Sighash.digest (modeMessage 0x82)).bytes = modeOneInputOmitDigest := by
  refine modeDigest #[0xc9f9121b, 0x3ffc1239, 0x75f97b79, 0xec52b26a,
      0x2dcfa217, 0x45b8834e, 0x76e85d09, 0x4d02895f] ?_ (by decide +kernel)
  refine modeBlock #[0xeaf428fb, 0xcee65947, 0x6c0d0da6, 0x028045d7,
      0x6feb271b, 0xddbfaf37, 0x1f9e0f46, 0xd97696a7]
    (by decide +kernel) (by decide +kernel) ?_
  decide +kernel

private def modeOneInputOmitSecond : Nat :=
  0x14afa9a1cf16895a475fd8c982428ee37401daf71215152584db0c139615bbfc

/-- The two pushes contain a signature for ANYONECANPAY with NONE
and the original generator key. -/
def modeOneInputOmit : Fixture :=
  modeSource 0x82 modeOneInputOmitSecond (by decide +kernel)

/-- The signing bytes and signature for ANYONECANPAY with NONE
give a passing independent verdict on input two. -/
theorem modeOneInputOmit_accepts :
    (modeMessage 0x82).length = 80 ∧
    ModeFields modeOneInputOmit 0x82 modeOneInputOmitDigest ∧
    scriptCheck .none allCoins 2 (modeTx modeOneInputOmit) = true := by
  refine ⟨by decide +kernel,
    modeSource_accepts (method := 0x82) (second := modeOneInputOmitSecond) (by decide +kernel)
      ?_ ?_ modeOneInputOmitHash ?_⟩ <;> decide +kernel

end BtcLean.Impl.ISA.Spend.LegacyHashExample
