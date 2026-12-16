import BtcLean.Impl.ISA.Spend.LegacyHashModeFields
import BtcLean.Impl.ISA.Spend.LegacyHashModeBlocks

/-!
  # Signed examples for NONE and present SINGLE

  The public test key and nonce stay fixed. The signing equation
  uses the full final method byte for each computed digest.

  Checked claims:
  * The independent Script check accepts both concrete signatures.
-/

namespace BtcLean.Impl.ISA.Spend.LegacyHashExample

open BtcLean.Secp256k1 BtcLean.Script

set_option maxRecDepth 65536


/-- The double SHA-256 of the 162-byte message for NONE. -/
def modeOmitDigest : List UInt8 :=
  [221, 219, 108, 226, 147, 114, 186, 164, 219, 36, 251, 201, 80, 84, 104, 163,
    115, 179, 78, 129, 217, 243, 255, 123, 156, 8, 73, 163, 158, 230, 195, 104]

private theorem modeOmitHash :
    (Sighash.digest (modeMessage 2)).bytes = modeOmitDigest := by
  refine modeDigest #[0xad24e24a, 0xe9c02c4d, 0x5df2b6ec, 0x29778dd6,
      0xdde40111, 0x485de547, 0x351ddacc, 0x53ab2f8f] ?_ (by decide +kernel)
  refine modeBlock #[0xfbfdba56, 0x3862e30a, 0x1a14bdb5, 0x6c89660f,
      0x407a17da, 0x152f087e, 0x24fee943, 0x5cbcd37b]
    (by decide +kernel) (by decide +kernel) ?_
  refine modeBlock #[0xeebbdc77, 0x3dd31103, 0x7ad57cba, 0xc121cdef,
      0xfc272849, 0xf835bd27, 0xdbe19e8f, 0xde594956]
    (by decide +kernel) (by decide +kernel) ?_
  decide +kernel

private def modeOmitSecond : Nat :=
  0x5799d3618d4f765130c55e5f1edb73abbba06e765879881936286c71e5a899bf

/-- The two pushes contain a signature for NONE
and the original generator key. -/
def modeOmit : Fixture :=
  modeSource 2 modeOmitSecond (by decide +kernel)

/-- The signing bytes and signature for NONE
give a passing independent verdict on input two. -/
theorem modeOmit_accepts :
    (modeMessage 2).length = 162 ∧
    ModeFields modeOmit 2 modeOmitDigest ∧
    scriptCheck .none allCoins 2 (modeTx modeOmit) = true := by
  refine ⟨by decide +kernel,
    modeSource_accepts (method := 2) (second := modeOmitSecond) (by decide +kernel)
      ?_ ?_ modeOmitHash ?_⟩ <;> decide +kernel

/-- The double SHA-256 of the 190-byte message for present SINGLE. -/
def modeSelectedDigest : List UInt8 :=
  [98, 19, 190, 122, 175, 2, 175, 209, 14, 183, 142, 47, 57, 110, 178, 35,
    210, 29, 73, 214, 179, 9, 173, 86, 229, 35, 145, 98, 119, 79, 164, 49]

private theorem modeSelectedHash :
    (Sighash.digest (modeMessage 3)).bytes = modeSelectedDigest := by
  refine modeDigest #[0x6cbdd41e, 0xb24368e6, 0x4c49a6c9, 0xd2053648,
      0x184aab4b, 0x007db07d, 0x7eb1b436, 0x4a575a25] ?_ (by decide +kernel)
  refine modeBlock #[0xfbfdba56, 0x3862e30a, 0x1a14bdb5, 0x6c89660f,
      0x407a17da, 0x152f087e, 0x24fee943, 0x5cbcd37b]
    (by decide +kernel) (by decide +kernel) ?_
  refine modeBlock #[0xeebbdc77, 0x3dd31103, 0x7ad57cba, 0xc121cdef,
      0xfc272849, 0xf835bd27, 0xdbe19e8f, 0xde594956]
    (by decide +kernel) (by decide +kernel) ?_
  refine modeBlock #[0xe38bb8aa, 0xb2ddcf1f, 0xf11c60b8, 0xb05a7003,
      0xe0263ee6, 0x85c576dc, 0xc00b0c1a, 0x6510c700]
    (by decide +kernel) (by decide +kernel) ?_
  decide +kernel

private def modeSelectedSecond : Nat :=
  0xdbd224f9a8df6b7d6457f0c507f5bd2ad4b946b1e0d7d6303f1612bd8e47bbc9

/-- The two pushes contain a signature for present SINGLE
and the original generator key. -/
def modeSelected : Fixture :=
  modeSource 3 modeSelectedSecond (by decide +kernel)

/-- The signing bytes and signature for present SINGLE
give a passing independent verdict on input two. -/
theorem modeSelected_accepts :
    (modeMessage 3).length = 190 ∧
    ModeFields modeSelected 3 modeSelectedDigest ∧
    scriptCheck .none allCoins 2 (modeTx modeSelected) = true := by
  refine ⟨by decide +kernel,
    modeSource_accepts (method := 3) (second := modeSelectedSecond) (by decide +kernel)
      ?_ ?_ modeSelectedHash ?_⟩ <;> decide +kernel

end BtcLean.Impl.ISA.Spend.LegacyHashExample
